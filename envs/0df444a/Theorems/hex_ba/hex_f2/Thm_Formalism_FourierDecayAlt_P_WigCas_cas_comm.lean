-- Prove2me | Theorems.hex_ba.hex_f2.Thm_Formalism_FourierDecayAlt_P_WigCas_cas_comm
-- name    : Formalism.FourierDecayAlt.P.WigCas.cas_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:27:23.480177+00:00
-- url     : https://prove2.me/theorems/baf206bb-f682-55bf-8f62-7f7e8a89c3a2
-- title:
--   Wig Cas: cas comm
-- statement:
--   The Wig Cas construction uses the cas comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutBPEqWigMapsValueECas.lean#L14-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutBPEqWigMapsValueECas.lean#L14-L35

import Definitions.hex_48.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowKAllPos
import Definitions.hex_b8.hex_6f.Def_Formalism_HermitianCurvature_CapelliDeterminantAndBranching
import Definitions.hex_03.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBPEqWigMapsValueECas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WigCas
open Formalism.REAL Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Qr
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.FourierDecayAlt.P.WigCas.cas_comm {A : Type*} [Ring A] {n : ℕ} {E : Fin n → Fin n → A} (hE : GlRel E) (c d : Fin n) :
    Cas E * E c d = E c d * Cas E := by sorry
