-- Prove2me | Theorems.hex_c8.hex_8f.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_cp_td_bu
-- name    : Formalism.FourierDecayAlt.P.CutMP.ContPf.cp_td_bu
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:53:51.557098+00:00
-- url     : https://prove2.me/theorems/c88fe4c8-a468-5650-b99b-2d9925eb8d48
-- title:
--   Cont Pf: cp td bu
-- statement:
--   The Cont Pf construction uses the cp td bu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpPContPf.lean#L176-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpPContPf.lean#L176-L183

import Definitions.hex_c5.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPCont
import Definitions.hex_ce.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResGContDiffAt
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_c9.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPContPf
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
open Formalism.FourierDecayAlt.P.CutMP.ContPf

theorem Formalism.FourierDecayAlt.P.CutMP.ContPf.cp_td_bu {R : Type*} [Ring R] {a c d : ℕ → R} (h : Sep a c d) (r : ℕ) :
    td a c d r r 0 = (bu a c d r).1 ∧ td a c d r r 1 = (bu a c d r).2 := by sorry
