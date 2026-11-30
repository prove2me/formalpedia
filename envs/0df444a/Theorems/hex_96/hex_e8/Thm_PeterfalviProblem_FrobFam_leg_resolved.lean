-- Prove2me | Theorems.hex_96.hex_e8.Thm_PeterfalviProblem_FrobFam_leg_resolved
-- name    : PeterfalviProblem.FrobFam.leg_resolved
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:40:42.166804+00:00
-- url     : https://prove2.me/theorems/96e806ea-1ffa-5233-8800-755c839df445
-- title:
--   Frob Fam: leg resolved
-- statement:
--   Both cases at once. The Boolean `b` says whether `h / δ₀` is a square. The leg goes from `h`
--   to `h δ₁ / δ₀`, with weights `legWeight K(p) K(r) b · (h / δ₀)ᵉ` and
--   `legWeight K(r) K(p) b · (h / δ₀)ᵉ`; here we use that `e` is odd.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L489-L522
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L489-L522

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.FrobFam.leg_resolved (data : Witness p q G) (hp : p = 3) (hq : q ≠ 0)
    {e : ℕ} (he : Odd e)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {p₀ p₁ r₀ r₁ : normOneUnits p q}
    (hpp : normOneVal p₀ = normOneVal p₁ + 1) (hrr : normOneVal r₀ = normOneVal r₁ + 1)
    (hA0 : normOneVal r₀ ^ e - normOneVal p₀ ^ e ≠ 0) {h : GaloisField p q} (hh0 : h ≠ 0)
    (b : Bool)
    (hs : cond b (IsSquare (h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹))
      (IsSquare (-(h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹)))) :
    FrobFam data e h
      (h * ((normOneVal r₁ ^ e - normOneVal p₁ ^ e)
        * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹))
      (legWeight (normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e))
          (normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e)) b
        * (h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹) ^ e)
      (legWeight (normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e))
          (normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e)) b
        * (h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹) ^ e) := by sorry
