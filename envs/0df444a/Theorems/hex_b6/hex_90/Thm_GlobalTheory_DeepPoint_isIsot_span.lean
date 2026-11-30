-- Prove2me | Theorems.hex_b6.hex_90.Thm_GlobalTheory_DeepPoint_isIsot_span
-- name    : GlobalTheory.DeepPoint.isIsot_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:45:27.975316+00:00
-- url     : https://prove2.me/theorems/b690226b-be64-5104-88a7-7cfb758c2bc5
-- title:
--   Deep Point: is Isot span
-- statement:
--   The Deep Point construction uses the is Isot span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AutomorphicPointExistsIsotropicReductionOfSmallS.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AutomorphicPointExistsIsotropicReductionOfSmallS.lean#L49-L58

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_33.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmallFundamentalSetRealUnipotent
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Definitions.hex_78.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFlagIsotropicSelfDual
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConsecutiveRatioLeRpow
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_7e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HformSpanEqZero
import Definitions.hex_09.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicPointExistsIsotropicReductionOfSmallS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Formalism.MainNotions.S GlobalTheory.Count Formalism.REAL Formalism.HN
noncomputable section
open GlobalTheory GlobalTheory.DeepPoint

theorem GlobalTheory.DeepPoint.isIsot_span (I : AutInst) (R : Submodule (𝓞 I.E) (Fin I.n → I.E)) (h0 : R ≠ ⊥)
    (hiso : ∀ y ∈ R, ∀ z ∈ R, Formalism.UG.hform (starRingEnd I.E) I.J y z = 0) :
    I.IsIsot (Submodule.span I.E (R : Set (Fin I.n → I.E))) := by sorry
