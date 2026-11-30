-- Prove2me | Theorems.hex_82.hex_10.Thm_GlobalTheory_ConjugateType_map_star_Jm
-- name    : GlobalTheory.ConjugateType.map_star_Jm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:51:33.19935+00:00
-- url     : https://prove2.me/theorems/82101c17-b152-4e6b-a65b-7b571ccf665f
-- title:
--   Conjugate Type: map star Jm
-- statement:
--   The Conjugate Type construction uses the map star Jm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConjugateUnitaryKTypeSameWeight.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConjugateUnitaryKTypeSameWeight.lean#L80-L83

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

theorem GlobalTheory.ConjugateType.map_star_Jm {k : ℕ} (ε : Fin k → Bool) : (Formalism.REAL.Jm ε).map star = Formalism.REAL.Jm ε := by sorry
