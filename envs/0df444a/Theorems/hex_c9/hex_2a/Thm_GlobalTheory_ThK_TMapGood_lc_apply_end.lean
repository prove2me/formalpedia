-- Prove2me | Theorems.hex_c9.hex_2a.Thm_GlobalTheory_ThK_TMapGood_lc_apply_end
-- name    : GlobalTheory.ThK.TMapGood.lc_apply_end
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T05:45:16.775854+00:00
-- url     : https://prove2.me/theorems/c92a940b-2d03-5f32-998e-26cbe2f3eff8
-- title:
--   TMap Good: lc apply end
-- statement:
--   The TMap Good construction uses the lc apply end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPolDataAlmostAllPlaces.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPolDataAlmostAllPlaces.lean#L31-L33

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Definitions.hex_55.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchLinearCombination
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferencesSpanIntertwiners
import Definitions.hex_c0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsLocalIdentity
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelCoinvariantStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_05.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorizationStatement
import Definitions.hex_3c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleInnerUnitaryCompatibleStatement
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLocalGlobalStatement
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPolDataAlmostAllPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.TMapGood
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.TMapGood.lc_apply_end {ι M : Type} [AddCommGroup M] [Module ℂ M] (T : ι → Module.End ℂ M) (z : ι →₀ ℂ) (x : M) :
    Finsupp.linearCombination ℂ T z x = Finsupp.linearCombination ℂ (fun i => T i x) z := by sorry
