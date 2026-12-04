-- Prove2me | Theorems.hex_9d.hex_87.Thm_Formalism_FourierDecayAlt_P_CutSE_comm_eU_bT
-- name    : Formalism.FourierDecayAlt.P.CutSE.comm_eU_bT
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:20:35.172464+00:00
-- url     : https://prove2.me/theorems/9d873ee8-2a55-5e99-a202-4d754aecf3d6
-- title:
--   Cut SE: comm e U b T
-- statement:
--   The Cut SE construction uses the comm e U b T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpansionSiteZeroInduction.lean#L189-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpansionSiteZeroInduction.lean#L189-L195

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_01.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpansionSiteZeroInduction
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.CutSE.comm_eU_bT (σ : Site A) {a : S} (i j : Fin 2) : ∀ w : List (Letter ℂ S), a ∉ w.map Letter.intersection_update_fsHerm_neg_one →
    Commute (eU a i j : SlopeTestRemainingChoices S A) (bT σ w)
  := by sorry
