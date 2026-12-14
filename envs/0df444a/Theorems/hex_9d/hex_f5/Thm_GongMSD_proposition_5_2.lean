-- Prove2me | Theorems.hex_9d.hex_f5.Thm_GongMSD_proposition_5_2
-- name    : GongMSD.proposition_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:57.698931+00:00
-- url     : https://prove2.me/theorems/9df5028d-bf96-50d9-a680-5d60f96eda9b
-- title:
--   Proposition 5.2 — punctured $\Lambda_\Gamma$-triorthogonal spaces give CSS codes with Eq. (110) and $d_X\ge d(C)-k$, $d_Z\ge d(C^\perp)-k$
-- statement:
--   Let $C\subseteq\mathbb F_q^n$ ($\mathrm{char}=p$) be a linear code of dimension $m$ that is $\Lambda_\Gamma$-orthogonal for $\lambda(x,y,z)=x^{e_0}y^{e_1}z^{e_2}$, $e_j$ powers of $p$. Let $I=\{i_1,\dots,i_k\}$ (distinct) and $J=[n]\setminus I$. A sufficient condition for (2) below is $k<d(C)$. Assume (1) $C|_I=\mathbb F_q^k$ and (2) no nonzero codeword is supported in $I$. Then $C$ has a basis $\tilde g_1,\dots,\tilde g_m$ in systematic form ($\tilde g_a|_I=e_a$ for $a\le k$, $0$ for $a>k$), and for every such basis the punctured rows $g_a=\tilde g_a|_J$ are linearly independent, satisfy $\Lambda_{\Gamma|_J}(g_a,g_b,g_c)=-\Gamma_{i_a}$ if $1\le a=b=c\le k$ and $0$ otherwise (Eq. (110)), and the CSS code with X stabilizers $\mathrm{rowspan}(G_0)$ and X logicals $G_1$ has $d_X\ge d(C)-k$ and $d_Z\ge d(C^\perp)-k$ (Eq. (111)).
--
--   Differences from the source:
--   - reading: $-\Gamma_a$ in Eq. (110) → $-\Gamma_{i_a}$, $\Gamma$ at the $a$-th punctured coordinate; reason: the proof: row $a$ of $\tilde G$ is $(e_a\,|\,g_a)$, so the $I$-part of $\Lambda_\Gamma$ is $\Gamma_{i_a}$
--   - reading: "After reordering … a generator matrix of C has the form …" → existence of a systematic basis, and the conclusions for every systematic basis; reason: the statement does not depend on the choice
--   - encoding: distances and $d(C)-k$ → values in $\mathbb N\cup\{\infty\}$ with truncated subtraction; reason: same bounds; a negative bound is vacuous
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Proposition 5.2, p. 44

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

open Classical in
/-- **Proposition 5.2** (punctured triorthogonal spaces; arXiv:2608.09727v1, p. 44). Let `C ⊆ F_q^n`
(`char F_q = p`) of dimension `m` be `Λ_Γ`-orthogonal for `λ = x^{e₀}y^{e₁}z^{e₂}` (`e_j` powers of
`p`), `I = {i_1,…,i_k}` (an injection `I : Fin k → Fin n`), `J = [n] \ I`, with (1) `C|_I = F_q^k` and
(2) puncturing on `I` injective on `C`. Then `C` has a basis in systematic form `(I_k G_1; 0 G_0)` on
`(I, J)`; for every such basis the punctured rows `g_a` (`a < m`) are linearly independent, satisfy
`Λ_{Γ|J}(g_a, g_b, g_c) = -Γ_{i_a}` if `a = b = c < k` and `0` otherwise (Eq. (110)), and the CSS
code (X stabilizers `rowspan G_0`, X logicals `G_1`) has `d_X ≥ d(C) - k`, `d_Z ≥ d(C^⊥) - k`
(Eq. (111)). Moreover `k < d(C)` implies (2). -/
theorem proposition_5_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : ℕ) [CharP F p]
    {n k : ℕ} (C : Submodule F (Fin n → F)) (Γ : Fin n → F) (e : Fin 3 → ℕ)
    (he : ∀ j, ∃ t : ℕ, e j = p ^ t) (hC : IsLambdaOrth e Γ C) (I : Fin k → Fin n)
    (hI : Function.Injective I) :
    let J := {j : Fin n // j ∉ Set.range I}
    let m := Module.finrank F C
    let IsSystematic : (Fin m → Fin n → F) → Prop := fun c =>
      (∀ a, c a ∈ C) ∧ LinearIndependent F c ∧
        ∀ a (b : Fin k), c a (I b) = if a.val = b.val then 1 else 0
    (k < minDistance C → ∀ c ∈ C, (∀ j, j ∉ Set.range I → c j = 0) → c = 0) ∧
    ((∀ y : Fin k → F, ∃ c ∈ C, ∀ a, c (I a) = y a) →
      (∀ c ∈ C, (∀ j, j ∉ Set.range I → c j = 0) → c = 0) →
      (∃ c, IsSystematic c) ∧
      ∀ c : Fin m → Fin n → F, IsSystematic c →
        let g : Fin m → J → F := fun a j => c a j.1
        LinearIndependent F g ∧
        (∀ a b d : Fin m, lambdaForm e (fun j : J => Γ j.1) (g a) (g b) (g d) =
          if h : a = b ∧ b = d ∧ a.val < k then -Γ (I ⟨a.val, h.2.2⟩) else 0) ∧
        minDistance C - k ≤ xDistance g k ∧ minDistance (orthSpace C) - k ≤ zDistance g k) := by sorry

end GongMSD
