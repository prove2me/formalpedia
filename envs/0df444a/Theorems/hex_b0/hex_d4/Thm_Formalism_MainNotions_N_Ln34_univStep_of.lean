-- Prove2me | Theorems.hex_b0.hex_d4.Thm_Formalism_MainNotions_N_Ln34_univStep_of
-- name    : Formalism.MainNotions.N.Ln34.univStep_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:52:35.507601+00:00
-- url     : https://prove2.me/theorems/b0d45c4a-8b8e-51fe-ac84-47c597673009
-- title:
--   Ln34: univ Step of
-- statement:
--   The Ln34 construction uses the univ Step of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionFree.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionFree.lean#L19-L26

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_eb.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapStep
import Definitions.hex_eb.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_ModelKStep
import Definitions.hex_2e.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_FirstFrameStepImplication
import Definitions.hex_82.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionRingInput
import Definitions.hex_83.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_UpPositionHypothesis
import Definitions.hex_c6.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules

theorem Formalism.MainNotions.N.Ln34.univStep_of (hL : UnivLinkStep) (hd : DvdStep) (hR : InvLiftStep) (hC : ClassMapStep)
    (hH : FrameStep) (hM : ModelFStep) (hU1 : FirstFrameHypothesis) (hk : KapPiStep) (hU2 : SecondPropositionHypothesis)
    (hD : DownSlotHypothesis) (hUp : UpSlotHypothesis) (hMx : MixedSlotHypothesis) : UnivStep := by sorry
