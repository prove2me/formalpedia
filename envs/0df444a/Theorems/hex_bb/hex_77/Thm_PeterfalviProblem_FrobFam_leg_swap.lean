-- Prove2me | Theorems.hex_bb.hex_77.Thm_PeterfalviProblem_FrobFam_leg_swap
-- name    : PeterfalviProblem.FrobFam.leg_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:40:37.646274+00:00
-- url     : https://prove2.me/theorems/bb7763e1-60d6-5e8e-8eee-d442f0f1176e
-- title:
--   Frob Fam: leg swap
-- statement:
--   If `-h / δ₀` is a square, the edge from `r` to `p` gives a leg from `h` to `h δ₁ / δ₀` with
--   weights `K(r) (-h / δ₀)ᵉ` and `K(p) (-h / δ₀)ᵉ`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L450-L474
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L450-L474

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.FrobFam.leg_swap (data : Witness p q G) (hp : p = 3) (hq : q ≠ 0) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {p₀ p₁ r₀ r₁ : normOneUnits p q}
    (hpp : normOneVal p₀ = normOneVal p₁ + 1) (hrr : normOneVal r₀ = normOneVal r₁ + 1)
    (hA0 : normOneVal r₀ ^ e - normOneVal p₀ ^ e ≠ 0) {h : GaloisField p q} (hh0 : h ≠ 0)
    (hs : IsSquare (-(h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹))) :
    FrobFam data e h
      (h * ((normOneVal r₁ ^ e - normOneVal p₁ ^ e)
        * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹))
      ((normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e))
        * (-(h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹)) ^ e)
      ((normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e))
        * (-(h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹)) ^ e) := by sorry
