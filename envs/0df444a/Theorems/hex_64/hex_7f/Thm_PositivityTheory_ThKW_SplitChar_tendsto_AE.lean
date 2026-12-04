-- Prove2me | Theorems.hex_64.hex_7f.Thm_PositivityTheory_ThKW_SplitChar_tendsto_AE
-- name    : PositivityTheory.ThKW.SplitChar.tendsto_AE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:07.854508+00:00
-- url     : https://prove2.me/theorems/647fe23d-1d6c-5b94-85f1-f3a7c807ec80
-- title:
--   Split Char: tendsto AE
-- statement:
--   The Split Char construction uses the tendsto AE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/ExistsSplitAt.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/ExistsSplitAt.lean#L19-L29

import Mathlib
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_44.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitAt
import Definitions.hex_1f.hex_57.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsMore
import Definitions.hex_71.hex_d5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ExistsSplitAt
import Theorems.hex_41.hex_1e.Thm_GlobalTheory_SplitCharTrivial_tendsto_AE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.SplitChar
open Filter Topology
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF
open GlobalTheory.UnRep GlobalTheory.SplitCharTrivial GlobalTheory.SplitIdem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.ThKW.SplitChar.tendsto_AE {x : ℕ → AEF F E} {x₀ : AEF F E}
    (h1 : Tendsto (fun k => infPartF F E (x k)) atTop (𝓝 (infPartF F E x₀)))
    (h2 : Tendsto (fun k => finPartF F E (x k)) atTop (𝓝 (finPartF F E x₀))) : Tendsto x atTop (𝓝 x₀) := by sorry
