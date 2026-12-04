-- Prove2me | Theorems.hex_c6.hex_75.Thm_Formalism_IndefR_AutomorphicEvaluation_measurable_of_borel
-- name    : Formalism.IndefR.AutomorphicEvaluation.measurable_of_borel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:37:23.623639+00:00
-- url     : https://prove2.me/theorems/c675a7c4-7c81-54c4-a45b-ccc6390b36dd
-- title:
--   Automorphic Evaluation: measurable of borel
-- statement:
--   The Automorphic Evaluation construction uses the measurable of borel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SquareIntegrableTransferOfFundamentalDomains.lean#L167-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SquareIntegrableTransferOfFundamentalDomains.lean#L167-L172

import Definitions.hex_ce.hex_78.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransfer
import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Definitions.hex_27.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransferOfFundamentalDomains
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory Formalism.L2.Theta Formalism.L2.SG.RowDict
open Formalism Formalism.IndefR Formalism.IndefR.AutomorphicEvaluation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.AutomorphicEvaluation.measurable_of_borel (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (ι : GA D (D.sp.Y 0) ≃ₜ* X.B.I.GA)
    (hB : BorelSpace X.B.I.GA) :
    Measurable (ι.toMulEquiv : GA D (D.sp.Y 0) → X.B.I.GA) ∧
      Measurable (ι.toMulEquiv.symm : X.B.I.GA → GA D (D.sp.Y 0)) := by sorry
