-- Prove2me | Theorems.hex_8c.hex_02.Thm_Formalism_FourierDecayAlt_P_TLA_M2_io_comm
-- name    : Formalism.FourierDecayAlt.P.TLA.M2.io_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:42:22.731356+00:00
-- url     : https://prove2.me/theorems/8c02a322-66ca-47f8-9307-52c8279255cc
-- title:
--   M2: io comm
-- statement:
--   The M2 construction uses the io comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarStartConjugationIdentity.lean#L173-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarStartConjugationIdentity.lean#L173-L177

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_c9.hex_1f.Thm_Formalism_FourierDecayAlt_P_Fr10_io_comm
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.TLA.M2.io_comm {a : A} {M : SlopeTestRemainingChoices S A} (h : ∀ i j, Commute a (M i j)) : Commute (io a) M := by sorry
