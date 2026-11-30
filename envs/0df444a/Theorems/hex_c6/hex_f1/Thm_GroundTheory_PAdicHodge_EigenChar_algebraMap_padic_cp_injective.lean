-- Prove2me | Theorems.hex_c6.hex_f1.Thm_GroundTheory_PAdicHodge_EigenChar_algebraMap_padic_cp_injective
-- name    : GroundTheory.PAdicHodge.EigenChar.algebraMap_padic_cp_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:58:53.498076+00:00
-- url     : https://prove2.me/theorems/c6f157ed-d041-5f39-b7ff-c2ca574f23b9
-- title:
--   Eigen Char: algebra Map padic cp injective
-- statement:
--   The Eigen Char construction uses the algebra Map padic cp injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenChar.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenChar.lean#L15-L16

import Mathlib
import Definitions.hex_5e.hex_9b.Def_GroundTheory_PAdicHodge_BCrisEigenFrob
import Definitions.hex_69.hex_7f.Def_GroundTheory_PAdicHodge_BCrisEigenChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.EigenChar
open GroundTheory.LocalField EigenWitt
variable {p : ℕ} [hp : Fact p.Prime]

theorem GroundTheory.PAdicHodge.EigenChar.algebraMap_padic_cp_injective : Function.Injective (algebraMap ℚ_[p] ℂ_[p]) := by sorry
