-- Prove2me | Theorems.hex_6f.hex_fa.Thm_PositivityTheory_Rg_Rsw_L_LGenK_cj_cj
-- name    : PositivityTheory.Rg.Rsw.L.LGenK.cj_cj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:07:57.086709+00:00
-- url     : https://prove2.me/theorems/6ffa94fe-89ac-42be-9d54-ccb7fbd2b2fe
-- title:
--   LGen K: cj cj
-- statement:
--   The LGen K construction uses the cj cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKA.lean#L102-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKA.lean#L102-L103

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

theorem PositivityTheory.Rg.Rsw.L.LGenK.cj_cj (hs : ∀ x, s (s x) = x) {m p : Type} (M : Matrix m p R) : cj s (cj s M) = M := by sorry
