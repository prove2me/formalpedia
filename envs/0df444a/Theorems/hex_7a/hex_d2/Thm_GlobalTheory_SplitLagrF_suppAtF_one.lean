-- Prove2me | Theorems.hex_7a.hex_d2.Thm_GlobalTheory_SplitLagrF_suppAtF_one
-- name    : GlobalTheory.SplitLagrF.suppAtF_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:57:00.656252+00:00
-- url     : https://prove2.me/theorems/7ad257b3-1eb7-5f89-9495-ecc468caeef6
-- title:
--   Split Lagr F: supp At F one
-- statement:
--   The Split Lagr F construction uses the supp At F one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/SplitPlaceSiegelLawDiagonalLagrangianCharacter.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/SplitPlaceSiegelLawDiagonalLagrangianCharacter.lean#L27-L30

import Mathlib
import Definitions.hex_8d.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsAlt
import Definitions.hex_2f.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_WeilDatumDoubledTargetSiegelRuleImports
import Definitions.hex_a8.hex_85.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SplitPlaceSiegelLawDiagonalLagrangianCharacterIm
import Definitions.hex_24.hex_66.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_CAFInvol
import Definitions.hex_ce.hex_83.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ExistsForm
import Definitions.hex_a2.hex_7a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SplitPlaceSiegelLawDiagonalLagrangianCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.SplitLagrF

theorem GlobalTheory.SplitLagrF.suppAtF_one {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (e : AF F ⊗[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) : SuppAtF σ e J 1 := by sorry
