-- Prove2me | Theorems.hex_ae.hex_d5.Thm_GlobalTheory_IsoMean_isThetaFunO_bounded
-- name    : GlobalTheory.IsoMean.isThetaFunO_bounded
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:28:02.331532+00:00
-- url     : https://prove2.me/theorems/aed582b7-6bc0-5de7-b584-c890249d1aee
-- title:
--   Iso Mean: is Theta Fun O bounded
-- statement:
--   The Iso Mean construction uses the is Theta Fun O bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousIsotropicSandwichMeanTranslation.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousIsotropicSandwichMeanTranslation.lean#L9-L21

import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousIsotropicSandwichMeanTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.IsoMean

theorem GlobalTheory.IsoMean.isThetaFunO_bounded {D : D7} (V W : HSp D) (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1))
    (F : WO V W → ℂ) (hF : IsThetaFunO ψ V W F) : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C := by sorry
