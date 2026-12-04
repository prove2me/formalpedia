-- Prove2me | Theorems.hex_d6.hex_c1.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_conj_phD_sq
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.conj_phD_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:18:07.391567+00:00
-- url     : https://prove2.me/theorems/d6c1b080-e4a9-5874-ad14-c2b76c23395d
-- title:
--   Rep: conj ph D sq
-- statement:
--   The Rep construction uses the conj ph D sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepAsm.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepAsm.lean#L14-L24

import Definitions.hex_88.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapTP
import Definitions.hex_38.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapNrmW
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_61.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.conj_phD_sq {r : ℕ} {c : Fin r → ℂ} (hc : ∀ a, c a ≠ 0) :
    (conj (SSn.phD c)) ^ 2 = (∏ i, conj (c i)) * ∏ i, (c i)⁻¹ := by sorry
