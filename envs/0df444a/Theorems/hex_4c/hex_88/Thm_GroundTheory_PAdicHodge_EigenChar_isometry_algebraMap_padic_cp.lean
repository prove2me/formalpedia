-- Prove2me | Theorems.hex_4c.hex_88.Thm_GroundTheory_PAdicHodge_EigenChar_isometry_algebraMap_padic_cp
-- name    : GroundTheory.PAdicHodge.EigenChar.isometry_algebraMap_padic_cp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:58:44.459082+00:00
-- url     : https://prove2.me/theorems/4c884a21-fc4c-5450-9983-598fc6450ab3
-- title:
--   Eigen Char: isometry algebra Map padic cp
-- statement:
--   The Eigen Char construction uses the isometry algebra Map padic cp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenChar.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenChar.lean#L18-L19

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

theorem GroundTheory.PAdicHodge.EigenChar.isometry_algebraMap_padic_cp : Isometry (algebraMap ℚ_[p] ℂ_[p]) := by sorry
