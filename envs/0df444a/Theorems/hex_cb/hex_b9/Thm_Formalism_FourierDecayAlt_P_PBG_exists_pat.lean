-- Prove2me | Theorems.hex_cb.hex_b9.Thm_Formalism_FourierDecayAlt_P_PBG_exists_pat
-- name    : Formalism.FourierDecayAlt.P.PBG.exists_pat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:37:59.521507+00:00
-- url     : https://prove2.me/theorems/cbb90ec3-0ca4-593e-9597-39a21359f367
-- title:
--   PBG: exists pat
-- statement:
--   The PBG construction uses the exists pat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SigmaFiniteOfHaar.lean#L161-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SigmaFiniteOfHaar.lean#L161-L172

import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_cf.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RightSingleRule_PatEntryZero
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Formalism.FourierDecayAlt.Q.QRR

theorem Formalism.FourierDecayAlt.P.PBG.exists_pat (p q : Fin (2 * r + k + 1)) (h : C3.InNp k r p q) :
    ∃ l : Fin r, Pat k r l (Matrix.single p q (1 : ℂ)) := by sorry
