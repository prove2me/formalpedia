-- Prove2me | Theorems.hex_8b.hex_8c.Thm_LatticeLindbladSim_lemma_3_17
-- name    : LatticeLindbladSim.lemma_3_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:59.965712+00:00
-- url     : https://prove2.me/theorems/8b8c4ff3-9c28-5f38-aac5-f900ab03386d
-- title:
--   Lemma 3.17 — the post-selected U_in / W / swap / U_in† circuit equals O/Z
-- statement:
--   Let $H_1$, $H_2$, $H_A$ be finite-dimensional with bases $\iota$, $X$, $\alpha$ and distinguished basis states $|0\rangle_{H_2}=|x_0\rangle$, $|0\rangle_{H_A}=|a_0\rangle$. Let $O=\sum_{x,y}f(x,y)O_{x,y}\otimes|x\rangle\langle y|$ with $f>0$ symmetric, $W=\sum_{x,y}O_{y,x}\otimes|x,y\rangle\langle x,y|$, $g\ge0$ with $g(x,y)g(y,x)=f(x,y)^2$, $Z>\max_x\sum_yg(x,y)$, and $U_{in}$ a unitary on $H_2^{\otimes2}\otimes H_A$ with $U_{in}|x\rangle|0\rangle|0\rangle=Z^{-1/2}\sum_y\sqrt{g(x,y)}|x\rangle|y\rangle|0\rangle+|\perp_x\rangle$, $(I\otimes I\otimes|0\rangle\langle0|)|\perp_x\rangle=0$. Then the circuit of Eq. (83) — $U_{in}$ on the two $H_2$ registers and the second $H_A$ register, $W$, the swap of the two $H_2$ registers, $U_{in}^\dagger$ on the two $H_2$ registers and the first $H_A$ register, with the second $H_2$ register and both $H_A$ registers prepared in and projected onto $|0\rangle$ — equals $O/Z$: its $((i,x),(i',x'))$ entry is $f(x,x')O_{x,x'}(i,i')/Z$.
--
--   Differences from the source:
--   - reading: the circuit of Eq. (83) (figure, p. 20) → two distinct H_A registers: U_in acts on the second, U_in† on the first; registers ordered (H_1, H_2, H_2, H_A, H_A); reason: read from the figure; with one shared H_A register the identity is false (the garbage–garbage term ⟨⊥_x|W|⊥_y⟩ survives)
--   - reading: Hilbert spaces H_1, H_2, H_A and the states |0⟩ → finite-dimensional, given by finite bases ι, X, α with distinguished basis vectors x₀, a₀; reason: every use in the paper is finite-dimensional
--   - encoding: U_in|x⟩|0⟩|0⟩ = Z^{−1/2}Σ_y √g(x,y)|x⟩|y⟩|0⟩ + |⊥_x⟩ with (I⊗I⊗|0⟩⟨0|)|⊥_x⟩ = 0 → the matrix entries ⟨x', y, a₀|U_in|x, x₀, a₀⟩ = [x' = x] √(g(x,y)/Z) for all x, x', y; reason: the two formulations say the same about the |a₀⟩ component
-- source:
--   arXiv:2609.36203v1, Lemma 3.17, p. 19

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model

set_option autoImplicit false

open Matrix
open scoped Matrix

namespace LatticeLindbladSim

/-- **Lemma 3.17** (arXiv:2609.36203v1, pp. 19–21). Let `H_2` have the orthonormal basis `X`
(with `|0⟩_{H_2} = |x₀⟩`), `H_1` the basis `ι` and `H_A` the basis `α` (with `|0⟩_{H_A} = |a₀⟩`).
Let `O = ∑_{x,y} f(x,y) O_{x,y} ⊗ |x⟩⟨y|` with `f > 0` symmetric, `W = ∑_{x,y} O_{y,x} ⊗ |x,y⟩⟨x,y|` on
`H_1 ⊗ H_2^{⊗2}`, `g ≥ 0` with `g(x,y) g(y,x) = f(x,y)²`, `Z > max_x ∑_y g(x,y)`, and `U_in` a unitary on
`H_2^{⊗2} ⊗ H_A` with `U_in|x⟩|0⟩|0⟩ = Z^{−1/2} ∑_y √g(x,y) |x⟩|y⟩|0⟩ + |⊥_x⟩`,
`(I ⊗ I ⊗ |0⟩⟨0|)|⊥_x⟩ = 0`. Then the circuit of Eq. (83) — `U_in` on the two `H_2` registers and the
second `H_A` register, `W` on `H_1` and the two `H_2` registers, the swap of the two `H_2` registers,
`U_in†` on the two `H_2` registers and the first `H_A` register, with the second `H_2` register and both
`H_A` registers prepared in and projected onto `|0⟩` — equals `O/Z`. Registers are ordered
`(H_1, H_2, H_2, H_A, H_A)`. -/
theorem lemma_3_17 {ι X α : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    [Fintype α] [DecidableEq α] (x₀ : X) (a₀ : α) (O : X → X → Op ι) (f g : X → X → ℝ)
    (hf : ∀ x y, 0 < f x y) (hfs : ∀ x y, f x y = f y x) (hg : ∀ x y, 0 ≤ g x y)
    (hgf : ∀ x y, g x y * g y x = f x y ^ 2) (Z : ℝ) (hZ : ∀ x, ∑ y, g x y < Z)
    (Uin : Op ((X × X) × α)) (hU : Uin ∈ Matrix.unitaryGroup ((X × X) × α) ℂ)
    (hUin : ∀ x x' y, Uin ((x', y), a₀) ((x, x₀), a₀) =
      if x' = x then ((Real.sqrt (g x y / Z) : ℝ) : ℂ) else 0) :
    let Wm : Op (ι × X × X × α × α) := fun r c =>
      if r.2.1 = c.2.1 ∧ r.2.2.1 = c.2.2.1 ∧ r.2.2.2 = c.2.2.2 then O r.2.2.1 r.2.1 r.1 c.1 else 0
    let Uin2 : Op (ι × X × X × α × α) := fun r c =>
      if r.1 = c.1 ∧ r.2.2.2.1 = c.2.2.2.1 then
        Uin ((r.2.1, r.2.2.1), r.2.2.2.2) ((c.2.1, c.2.2.1), c.2.2.2.2) else 0
    let UinDag1 : Op (ι × X × X × α × α) := fun r c =>
      if r.1 = c.1 ∧ r.2.2.2.2 = c.2.2.2.2 then
        Uinᴴ ((r.2.1, r.2.2.1), r.2.2.2.1) ((c.2.1, c.2.2.1), c.2.2.2.1) else 0
    let swap : Op (ι × X × X × α × α) := fun r c =>
      if r.1 = c.1 ∧ r.2.1 = c.2.2.1 ∧ r.2.2.1 = c.2.1 ∧ r.2.2.2 = c.2.2.2 then 1 else 0
    ∀ (i i' : ι) (x x' : X),
      (UinDag1 * swap * Wm * Uin2) (i, x, x₀, a₀, a₀) (i', x', x₀, a₀, a₀) =
        ((f x x' / Z : ℝ) : ℂ) * O x x' i i' := by sorry

end LatticeLindbladSim
