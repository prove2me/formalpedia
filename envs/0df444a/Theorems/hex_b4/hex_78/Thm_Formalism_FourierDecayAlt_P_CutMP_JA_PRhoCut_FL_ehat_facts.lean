-- Prove2me | Theorems.hex_b4.hex_78.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_FL_ehat_facts
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL.ehat_facts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:15:17.579079+00:00
-- url     : https://prove2.me/theorems/b47885d0-e81a-5743-9806-7e69fcda9fff
-- title:
--   FL: ehat facts
-- statement:
--   The FL construction uses the ehat facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoFrameLoc.lean#L107-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoFrameLoc.lean#L107-L144

import Definitions.hex_83.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCut
import Definitions.hex_38.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapNrmW
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Definitions.hex_cd.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoFrameLoc
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL.ehat_facts {e₀ b : Fin (2 * r + k + 1) → ℂ} (hN : 0 < (herm (Hpk k r) b b).re)
    (hs : herm (Hpk k r) b e₀ ≠ 0) :
    herm (Hpk k r) (ehat k r e₀ b) (ehat k r e₀ b) = 1 ∧
      herm (Hpk k r) (ehat k r e₀ b) e₀ =
        ((‖herm (Hpk k r) b e₀‖ / Real.sqrt (herm (Hpk k r) b b).re : ℝ) : ℂ) ∧ phi k r e₀ b ≠ 0 := by sorry
