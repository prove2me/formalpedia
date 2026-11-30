-- Prove2me | Theorems.hex_a9.hex_a5.Thm_GlobalTheory_CompactHowe_Minors_isBorelVec_det
-- name    : GlobalTheory.CompactHowe.Minors.isBorelVec_det
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:00:50.470756+00:00
-- url     : https://prove2.me/theorems/a9a5686f-5510-5bc9-a9f2-16ecf20e2445
-- title:
--   Minors: is Borel Vec det
-- statement:
--   The Minors construction uses the is Borel Vec det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsJointHighestWeightLeadingMinorProduct.lean#L64-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsJointHighestWeightLeadingMinorProduct.lean#L64-L89

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_af.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsJointHighestWeightLeadingMinorProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.CompactHowe GlobalTheory.CompactHowe.Minors
variable {N n : ℕ}

theorem GlobalTheory.CompactHowe.Minors.isBorelVec_det (hn : n ≤ N) {k : ℕ} (hk : k ≤ n) :
    IsBorelVec hn (fun b => if (b : ℕ) < k then 1 else 0) (block hn hk).det := by sorry
