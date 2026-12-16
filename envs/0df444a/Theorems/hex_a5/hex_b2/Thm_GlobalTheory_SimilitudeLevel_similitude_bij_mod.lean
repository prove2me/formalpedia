-- Prove2me | Theorems.hex_a5.hex_b2.Thm_GlobalTheory_SimilitudeLevel_similitude_bij_mod
-- name    : GlobalTheory.SimilitudeLevel.similitude_bij_mod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:50:07.300552+00:00
-- url     : https://prove2.me/theorems/a5b2c0c8-d288-5338-9c83-55f322df47e7
-- title:
--   Similitude Level: similitude bij mod
-- statement:
--   The Similitude Level construction uses the similitude bij mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelLevelChangeBySymplecticSimilitude.lean#L19-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelLevelChangeBySymplecticSimilitude.lean#L19-L97

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_62.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegelObjectOfDescendedData
import Definitions.hex_96.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothCommGroupSchemeEqOfPowEqOfClosedPoint
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueAffineCover
import Definitions.hex_8a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLevelChangeBySymplecticSimilitude
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.SimilitudeLevel

theorem GlobalTheory.SimilitudeLevel.similitude_bij_mod (h N m : ℕ) (T : (Fin h ⊕ Fin h → ℤ) →ₗ[ℤ] (Fin h ⊕ Fin h → ℤ)) (hN : 0 < N)
    (hm : m.Coprime N) (hT : ∀ x y, omegaStd (T x) (T y) ≡ m * omegaStd x y [ZMOD N]) :
    (∀ a, (∃ b, T a = N • b) ↔ ∃ b, a = N • b) ∧ ∀ a', ∃ a c, a' = T a + N • c := by sorry
