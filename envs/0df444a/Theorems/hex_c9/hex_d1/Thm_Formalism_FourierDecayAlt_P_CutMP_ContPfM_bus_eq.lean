-- Prove2me | Theorems.hex_c9.hex_d1.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPfM_bus_eq
-- name    : Formalism.FourierDecayAlt.P.CutMP.ContPfM.bus_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:19:55.867605+00:00
-- url     : https://prove2.me/theorems/c9d1edd1-243c-5461-b060-448f8f15a6f1
-- title:
--   Cont Pf M: bus eq
-- statement:
--   The Cont Pf M construction uses the bus eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMContPf.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMContPf.lean#L45-L51

import Definitions.hex_02.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMCont
import Definitions.hex_c9.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPContPf
import Definitions.hex_10.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMContPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.ContPfM
variable {R : Type*} [Ring R] (a c d : ℕ → R)
variable {a c d}

theorem Formalism.FourierDecayAlt.P.CutMP.ContPfM.bus_eq : ∀ i, (bus a c d i).1 = prodM a c d 0 i 0 0 ∧ (bus a c d i).2 = prodM a c d 0 i 0 1
  := by sorry
