-- Prove2me | Theorems.hex_6d.hex_2f.Thm_Formalism_L2_SG_Pf_CarrierT_sliceBudget_decayThreshold
-- name    : Formalism.L2.SG.Pf.CarrierT.sliceBudget_decayThreshold
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:32:45.673171+00:00
-- url     : https://prove2.me/theorems/6d2f131d-cf86-5454-a294-4c0f75515249
-- title:
--   Carrier T: slice Budget decay Threshold
-- statement:
--   The Carrier T construction uses the slice Budget decay Threshold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PolynomialLeDecayThreshold.lean#L35-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PolynomialLeDecayThreshold.lean#L35-L57

import Mathlib
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_82.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PolynomialLeDecayThreshold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierT
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {Wp Wq : NumberField.InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]

theorem Formalism.L2.SG.Pf.CarrierT.sliceBudget_decayThreshold (S : Formalism.FourierDecayAlt.C.HidaSetting E Wp Wq) (Cc : ℝ) :
    Formalism.FourierDecayAlt.JCT.SliceBudget S (decayThreshold Cc S.G.k S.G.r) := by sorry
