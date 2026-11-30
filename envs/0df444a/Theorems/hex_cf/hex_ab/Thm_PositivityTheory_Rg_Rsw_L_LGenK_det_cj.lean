-- Prove2me | Theorems.hex_cf.hex_ab.Thm_PositivityTheory_Rg_Rsw_L_LGenK_det_cj
-- name    : PositivityTheory.Rg.Rsw.L.LGenK.det_cj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:42:26.14886+00:00
-- url     : https://prove2.me/theorems/cfab6d2f-5bdf-4a74-802d-8596ea1384f1
-- title:
--   LGen K: det cj
-- statement:
--   The LGen K construction uses the det cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKA.lean#L109-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKA.lean#L109-L110

import Mathlib
import Definitions.hex_b2.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {R : Type} [CommRing R] (s : R →+* R)

theorem PositivityTheory.Rg.Rsw.L.LGenK.det_cj (M : Matrix n n R) : (cj s M).det = s M.det := by sorry
