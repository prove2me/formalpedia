-- Prove2me | Theorems.hex_d1.hex_f6.Thm_Formalism_GM_prod_natDegree_coeff
-- name    : Formalism.GM.prod_natDegree_coeff
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:51:40.276964+00:00
-- url     : https://prove2.me/theorems/d1f660be-b8d1-480a-bef6-6481e4c321af
-- title:
--   GM: prod nat Degree coeff
-- statement:
--   The GM construction uses the prod nat Degree coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/DeterminantBlockLeadingTerm.lean#L7-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/DeterminantBlockLeadingTerm.lean#L7-L21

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

theorem Formalism.GM.prod_natDegree_coeff {K ι : Type*} [CommRing K] (s : Finset ι) (f : ι → K[X]) (d : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by sorry
