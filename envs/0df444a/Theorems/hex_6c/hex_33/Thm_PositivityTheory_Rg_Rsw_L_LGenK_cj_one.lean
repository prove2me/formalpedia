-- Prove2me | Theorems.hex_6c.hex_33.Thm_PositivityTheory_Rg_Rsw_L_LGenK_cj_one
-- name    : PositivityTheory.Rg.Rsw.L.LGenK.cj_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:32:09.142696+00:00
-- url     : https://prove2.me/theorems/6c33698a-874c-40dc-b5f0-2ceea1737f91
-- title:
--   LGen K: cj one
-- statement:
--   The LGen K construction uses the cj one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKA.lean#L99-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKA.lean#L99-L100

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
omit [Fintype n]

theorem PositivityTheory.Rg.Rsw.L.LGenK.cj_one : cj s (1 : Matrix n n R) = 1 := by sorry
