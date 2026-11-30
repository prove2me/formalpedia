-- Prove2me | Theorems.hex_6c.hex_f1.Thm_GlobalTheory_ConjugateType_map_star_mem_UJ
-- name    : GlobalTheory.ConjugateType.map_star_mem_UJ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:08:19.846062+00:00
-- url     : https://prove2.me/theorems/6cf16d50-13eb-5b56-92fb-b817d16a5df9
-- title:
--   Conjugate Type: map star mem UJ
-- statement:
--   The Conjugate Type construction uses the map star mem UJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConjugateUnitaryKTypeSameWeight.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConjugateUnitaryKTypeSameWeight.lean#L85-L89

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_37.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateUnitaryKTypeSameWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConjugateType

theorem GlobalTheory.ConjugateType.map_star_mem_UJ {k : ℕ} {ε : Fin k → Bool} {g : Matrix (Fin k) (Fin k) ℂ} (hg : g ∈ UJset ε) :
    g.map star ∈ UJset ε := by sorry
