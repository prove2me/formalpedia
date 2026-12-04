-- Prove2me | Theorems.hex_9e.hex_7a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_FL_herm_cdAt
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL.herm_cdAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:19:58.166558+00:00
-- url     : https://prove2.me/theorems/9e7a8f51-02d1-5b92-9a99-ae6a2399805c
-- title:
--   FL: herm cd At
-- statement:
--   The FL construction uses the herm cd At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoFrameLoc.lean#L63-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoFrameLoc.lean#L63-L73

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

theorem Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL.herm_cdAt {m : ℕ} (Hm : Matrix (Fin m) (Fin m) ℂ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Fin m → ℂ} {x : E} (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f x)
    (hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g x) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => herm Hm (f y) (g y)) x := by sorry
