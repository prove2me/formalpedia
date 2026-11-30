-- Prove2me | Theorems.hex_90.hex_f6.Thm_Formalism_FourierDecayAlt_P_PBI_hco_sum_left
-- name    : Formalism.FourierDecayAlt.P.PBI.hco_sum_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T10:00:17.787199+00:00
-- url     : https://prove2.me/theorems/90f6daff-dc21-46af-8066-74b7a230f313
-- title:
--   PBI: hco sum left
-- statement:
--   The PBI construction uses the hco sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HcoSmulRight.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HcoSmulRight.lean#L61-L66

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

theorem Formalism.FourierDecayAlt.P.PBI.hco_sum_left {ι : Type*} (s : Finset ι) (f : ι → Co r) (d : Co r) :
    hco T' (∑ i ∈ s, f i) d = ∑ i ∈ s, hco T' (f i) d := by sorry
