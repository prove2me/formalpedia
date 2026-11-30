-- Prove2me | Theorems.hex_7d.hex_1e.Thm_Formalism_FourierDecayAlt_P_TLA_L1_io_comm
-- name    : Formalism.FourierDecayAlt.P.TLA.L1.io_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:22:28.760976+00:00
-- url     : https://prove2.me/theorems/7d1e000d-2d17-4a7d-a7bd-0461bbefe3ec
-- title:
--   L1: io comm
-- statement:
--   The L1 construction uses the io comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MinusId.lean#L83-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MinusId.lean#L83-L87

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Theorems.hex_c9.hex_1f.Thm_Formalism_FourierDecayAlt_P_Fr10_io_comm
import Theorems.hex_c3.hex_30.Thm_Formalism_FourierDecayAlt_P_Fr3_io_comm
import Theorems.hex_96.hex_df.Thm_Formalism_FourierDecayAlt_P_Fr5_io_comm
import Theorems.hex_92.hex_45.Thm_Formalism_FourierDecayAlt_P_Fr7_io_comm
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_Fr8_io_comm
import Theorems.hex_5f.hex_61.Thm_Formalism_FourierDecayAlt_P_Fr9_io_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.L1
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}

theorem Formalism.FourierDecayAlt.P.TLA.L1.io_comm {s : A} {M : SlopeTestRemainingChoices S A} (h : ∀ i j, Commute s (M i j)) : Commute (io s : SlopeTestRemainingChoices S A) M := by sorry
