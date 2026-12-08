-- Prove2me | Theorems.hex_c0.hex_31.Thm_GongMSD_construction_5_10
-- name    : GongMSD.construction_5_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:10.205007+00:00
-- url     : https://prove2.me/theorems/c031447b-d03e-5296-8fc3-d3cc766b486a
-- title:
--   Construction 5.10 — $64T\to2CCZ$ at $2720p^4$ from the trace code of the Hermitian code $y^4+y=x^5$ over $\mathbb F_{16}$
-- statement:
--   Over $\mathbb F_{16}$ with $\alpha^4=\alpha+1$, on the 64 affine points of $y^4+y=x^5$, take the binary rows $\mathrm{tr}(\beta_jc)$, $\beta=(\alpha^3,\alpha^{12},\alpha^7,\alpha^{13})$, for $c=\mathrm{ev}(xy),\mathrm{ev}(x^3)$ (8 logical rows, in basis order) and $c=\mathrm{ev}(1),\mathrm{ev}(x),\mathrm{ev}(y)$ (12 stabilizer rows). Then: (i) $\sum_P\mathrm{tr}(\lambda xy)\mathrm{tr}(\mu xy)\mathrm{tr}(\nu x^3)=\mathrm{tr}((\lambda\mu^2+\lambda^2\mu)\nu^4)$; (ii) every odd triple intersection of distinct rows involves two $xy$-rows and one $x^3$-row; (iii) transversal $T$ implements the CCZ circuit on the odd triples up to Clifford corrections; (iv) with the third and fourth $x^3$-wires purged, the action is, up to Clifford corrections, $x_1(x_3+x_4+x_6)(x_5+x_4+x_6)+x_2(x_4+x_3+x_5)(x_6+x_3+x_5)$ (two decoupled CCZs after the CNOT relabelling), wires $x_1,x_2$ = the first two $x^3$-rows, $x_3,\dots,x_6$ = the $xy$-rows; (v) the Z-distance is $4$; no undetected Z error of weight $<4$ acts on the six retained logicals, exactly 2720 of weight $4$ do (the leading coefficient $2720p^4$ of the probability of any error), and 2368 of them act on each of the two output CCZs (per-state average $2368p^4$).
--
--   Differences from the source:
--   - reading: "the probability of any error is $2720p^4$" → exactly 2720 weight-4 binary Z errors pass all X checks and act on the retained logicals, and none of smaller weight; reason: Table 1: "leading-order probability of any error" under i.i.d. Z errors of rate $p$ on the 64 inputs; evidence/chk_510 confirms
--   - reading: "per-state average error probability equal to $2368p^4$" → 2368 weight-4 errors act nontrivially on each output CCZ after the CNOT relabelling $y=Ax$ of p. 50; reason: an error pattern $z$ on the $x$-wires becomes $A^{-\mathsf T}z$ on the $y$-wires
--   - encoding: wire labels of the figure on p. 50 → wires $x_1,x_2$ = binary rows 4, 5 ($x^3$ with $\beta_1,\beta_2$), purged rows 6, 7, $x_3,\dots,x_6$ = rows 0-3; reason: read from the figure; evidence confirms the pattern
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 5.10, p. 49

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

open Classical in
/-- **Construction 5.10** (`64T → 2CCZ` at `2720p⁴`; arXiv:2608.09727v1, pp. 49-50). Over `F_16`
(`α⁴ = α + 1`), on the 64 affine points of `y⁴ + y = x⁵`, take the trace-code rows `tr(β_j c)`
(`β = (α³, α¹², α⁷, α¹³)`) of `c = ev(xy), ev(x³)` (8 logical rows) and `ev(1), ev(x), ev(y)`
(12 stabilizer rows). Then: `Σ_P tr(λxy)tr(μxy)tr(νx³) = tr((λμ² + λ²μ)ν⁴)`; every odd triple
intersection of distinct rows involves two `xy`-rows and one `x³`-row; transversal `T` implements the
`CCZ` circuit on the odd triples up to Clifford corrections; with the third and fourth `x³` wires set
to `0`, the action is `x₁(x₃+x₄+x₆)(x₅+x₄+x₆) + x₂(x₄+x₃+x₅)(x₆+x₃+x₅)` (two decoupled `CCZ`s after
the CNOT relabelling) up to Clifford corrections; the Z-distance is `4`; exactly 2720 weight-4 binary
`Z` errors are undetected and act on the six retained logicals (none of smaller weight), and 2368 of
them act on each of the two output `CCZ`s. -/
theorem construction_5_10 (α : BinField 4) (hα : α ^ 4 = α + 1) :
    let D := {p : BinField 4 × BinField 4 // IsHermitian16 p}
    let G := mat510 α
    -- the figure's wires `x₁,…,x₆` (after purging rows 6, 7): `x₁, x₂` = rows 4, 5; `x₃,…,x₆` = rows 0-3
    let xw : Fin 6 → Fin 20 := ![4, 5, 0, 1, 2, 3]
    -- the CNOT relabelling `y = A x` of p. 50 and the wires of the two output CCZs
    let A : Fin 6 → Fin 6 → ZMod 2 := ![![1,0,0,0,0,0], ![0,1,0,0,0,0], ![0,0,1,1,0,1],
      ![0,0,0,1,1,1], ![0,0,1,1,1,0], ![0,0,1,0,1,1]]
    let undetected : (D → ZMod 2) → Prop := fun e =>
      (∀ a : Fin 20, 8 ≤ a.val → ∑ p, G a p * e p = 0) ∧
        ∃ a : Fin 20, a.val < 6 ∧ ∑ p, G a p * e p ≠ 0
    let hitsOutput : Finset (Fin 6) → (D → ZMod 2) → Prop := fun W e =>
      ∃ z' : Fin 6 → ZMod 2, (∀ i, ∑ p, G (xw i) p * e p = ∑ j, A j i * z' j) ∧ ∃ j ∈ W, z' j ≠ 0
    (∀ l μ ν : BinField 4, ∑ p : D, tr (l * (p.1.1 * p.1.2)) * tr (μ * (p.1.1 * p.1.2)) *
        tr (ν * p.1.1 ^ 3) = tr ((l * μ ^ 2 + l ^ 2 * μ) * ν ^ 4)) ∧
    (∀ a b c : Fin 20, a ≠ b → b ≠ c → a ≠ c → ∑ p, G a p * G b p * G c p ≠ 0 →
      ((a.val / 4 = 0 ∧ b.val / 4 = 0 ∧ c.val / 4 = 1) ∨ (a.val / 4 = 0 ∧ b.val / 4 = 1 ∧ c.val / 4 = 0) ∨
        (a.val / 4 = 1 ∧ b.val / 4 = 0 ∧ c.val / 4 = 0))) ∧
    ImplementsUpToClifford 8 (tExponent (fun _ => 1) G)
      (fun z => 4 * ∑ a : Fin 20, ∑ b : Fin 20, ∑ c : Fin 20,
        if a < b ∧ b < c then liftBit 8 ((∑ p, G a p * G b p * G c p) * z a * z b * z c) else 0) ∧
    ImplementsUpToClifford 8
      (fun z => tExponent (fun _ => 1) G (fun a => if a.val = 6 ∨ a.val = 7 then 0 else z a))
      (fun z => let x := fun i => z (xw i)
        4 * liftBit 8 (x 0 * (x 2 + x 3 + x 5) * (x 4 + x 3 + x 5) +
          x 1 * (x 3 + x 2 + x 4) * (x 5 + x 2 + x 4))) ∧
    zDistance G 8 = 4 ∧
    (∀ e : D → ZMod 2, hammingNorm e < 4 → ¬ undetected e) ∧
    (Finset.univ.filter fun e : D → ZMod 2 => hammingNorm e = 4 ∧ undetected e).card = 2720 ∧
    (Finset.univ.filter fun e : D → ZMod 2 =>
        hammingNorm e = 4 ∧ undetected e ∧ hitsOutput {0, 2, 3} e).card = 2368 ∧
    (Finset.univ.filter fun e : D → ZMod 2 =>
        hammingNorm e = 4 ∧ undetected e ∧ hitsOutput {1, 4, 5} e).card = 2368 := by sorry

end GongMSD
