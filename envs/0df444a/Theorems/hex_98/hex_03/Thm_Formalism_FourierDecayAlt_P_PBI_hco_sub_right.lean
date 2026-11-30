-- Prove2me | Theorems.hex_98.hex_03.Thm_Formalism_FourierDecayAlt_P_PBI_hco_sub_right
-- name    : Formalism.FourierDecayAlt.P.PBI.hco_sub_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:45:13.788798+00:00
-- url     : https://prove2.me/theorems/9803ef48-9d15-42a5-94b9-7ceac8cc76b9
-- title:
--   PBI: hco sub right
-- statement:
--   The PBI construction uses the hco sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HcoSmulRight.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HcoSmulRight.lean#L38-L41

import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} (T' : ℝ)

theorem Formalism.FourierDecayAlt.P.PBI.hco_sub_right (c d d' : Co r) : hco T' c (d - d') = hco T' c d - hco T' c d' := by sorry
