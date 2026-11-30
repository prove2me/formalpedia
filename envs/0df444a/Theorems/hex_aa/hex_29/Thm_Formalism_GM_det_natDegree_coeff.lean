-- Prove2me | Theorems.hex_aa.hex_29.Thm_Formalism_GM_det_natDegree_coeff
-- name    : Formalism.GM.det_natDegree_coeff
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:22:31.69359+00:00
-- url     : https://prove2.me/theorems/aa29953e-b230-4475-83b3-59c681eba8a1
-- title:
--   GM: det nat Degree coeff
-- statement:
--   The GM construction uses the det nat Degree coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/DeterminantBlockLeadingTerm.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/DeterminantBlockLeadingTerm.lean#L31-L47

import Definitions.hex_60.hex_83.Def_Formalism_MahlerMeasure_Statement
import Definitions.hex_c2.hex_03.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_DeterminantBlockLeadingTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM
open Finset Polynomial

theorem Formalism.GM.det_natDegree_coeff {K : Type*} [CommRing K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K[X]) (N : ℕ)
    (c : Equiv.Perm (Fin n) → Fin n → ℕ) (hc : ∀ σ, ∑ i, c σ i = N)
    (hA : ∀ σ i, (A (σ i) i).natDegree ≤ c σ i) :
    A.det.natDegree ≤ N ∧
      A.det.coeff N = ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, (A (σ i) i).coeff (c σ i) := by sorry
