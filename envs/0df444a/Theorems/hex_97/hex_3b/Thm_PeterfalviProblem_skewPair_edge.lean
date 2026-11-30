-- Prove2me | Theorems.hex_97.hex_3b.Thm_PeterfalviProblem_skewPair_edge
-- name    : PeterfalviProblem.skewPair_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:40:13.342783+00:00
-- url     : https://prove2.me/theorems/973b368e-1d6b-435e-a258-ed6168355dd9
-- title:
--   Peterfalvi Problem: skew Pair edge
-- statement:
--   **The edge between two Paley points.** For Paley points `p` and `r`, the skew pair
--   `(δ₀, δ₁; K(p), K(r))` holds. Compare the two factorizations of `d(z)` given by
--   `layerFieldHom_two_factor`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L161-L212
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L161-L212

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.skewPair_edge (data : Witness p q G) (hp : p = 3) (hq : q ≠ 0) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    (p₀ p₁ r₀ r₁ : normOneUnits p q)
    (hpp : normOneVal p₀ = normOneVal p₁ + 1) (hrr : normOneVal r₀ = normOneVal r₁ + 1) :
    SkewPair data e (normOneVal r₀ ^ e - normOneVal p₀ ^ e)
      (normOneVal r₁ ^ e - normOneVal p₁ ^ e)
      (normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e))
      (normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e)) := by sorry
