-- Prove2me | Theorems.hex_ab.hex_da.Thm_Formalism_FourierDecayAlt_P_PBI_cvec_add
-- name    : Formalism.FourierDecayAlt.P.PBI.cvec_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:43:16.026324+00:00
-- url     : https://prove2.me/theorems/abdac0b5-d34d-5d6a-95cb-e822f33dc149
-- title:
--   PBI: cvec add
-- statement:
--   The PBI construction uses the cvec add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HcoSmulRight.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HcoSmulRight.lean#L90-L92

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
variable {k r : ℕ} {z' ν' : Fin (2 * r + k + 1) → ℂ}

theorem Formalism.FourierDecayAlt.P.PBI.cvec_add (c d : Co r) : cvec k z' ν' (c + d) = cvec k z' ν' c + cvec k z' ν' d := by sorry
