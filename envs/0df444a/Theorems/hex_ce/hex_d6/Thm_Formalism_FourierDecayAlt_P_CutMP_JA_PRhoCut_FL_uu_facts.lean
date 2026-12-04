-- Prove2me | Theorems.hex_ce.hex_d6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_FL_uu_facts
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL.uu_facts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:15:16.676286+00:00
-- url     : https://prove2.me/theorems/ced655a6-e03e-5688-b841-3e7ba8204588
-- title:
--   FL: uu facts
-- statement:
--   The FL construction uses the uu facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoFrameLoc.lean#L146-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoFrameLoc.lean#L146-L174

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

theorem Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL.uu_facts {e₀ b : Fin (2 * r + k + 1) → ℂ} (he : herm (Hpk k r) e₀ e₀ = 1) (hN : 0 < (herm (Hpk k r) b b).re)
    (hs : herm (Hpk k r) b e₀ ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ herm (Hpk k r) (uu k r e₀ b) (uu k r e₀ b) = ((2 + 2 * c : ℝ) : ℂ) ∧
      hh k r (uu k r e₀ b) e₀ = -ehat k r e₀ b := by sorry
