-- Prove2me | Theorems.hex_58.hex_94.Thm_GlobalTheory_ZH_ThetaSys_Test_mem_E_iff_of_norm_eq_one
-- name    : GlobalTheory.ZH.ThetaSys.Test.mem_E_iff_of_norm_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:28:08.720128+00:00
-- url     : https://prove2.me/theorems/5894b5b2-0bfb-5361-abb5-0d5c927156ab
-- title:
--   Test: mem E iff of norm eq one
-- statement:
--   The Test construction uses the mem E iff of norm eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L435-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L435-L468

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
open GlobalTheory.ZH.ThetaSys
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
variable {S}

theorem GlobalTheory.ZH.ThetaSys.Test.mem_E_iff_of_norm_eq_one {p : ℕ} [Fact p.Prime] {y : S.R →+* PadicAlgCl p} (τ : S.Test p y)
    (hth : ∀ x, ‖y ⟨S.th x, S.th_mem x⟩‖ = 1) (hev : ∀ x i, ‖y ⟨S.ev x i, S.ev_mem x i⟩‖ = 1)
    (v : S.J → PadicAlgCl p) : v ∈ τ.E ↔ ∀ j, ‖v j‖ ≤ 1 := by sorry
