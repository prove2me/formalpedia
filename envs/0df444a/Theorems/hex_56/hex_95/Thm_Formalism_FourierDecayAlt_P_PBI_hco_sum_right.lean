-- Prove2me | Theorems.hex_56.hex_95.Thm_Formalism_FourierDecayAlt_P_PBI_hco_sum_right
-- name    : Formalism.FourierDecayAlt.P.PBI.hco_sum_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:58:15.692578+00:00
-- url     : https://prove2.me/theorems/56952577-4bfa-4f4c-a8c8-463c957c0cb1
-- title:
--   PBI: hco sum right
-- statement:
--   The PBI construction uses the hco sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HcoSmulRight.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HcoSmulRight.lean#L68-L73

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

theorem Formalism.FourierDecayAlt.P.PBI.hco_sum_right {ι : Type*} (s : Finset ι) (c : Co r) (f : ι → Co r) :
    hco T' c (∑ i ∈ s, f i) = ∑ i ∈ s, hco T' c (f i) := by sorry
