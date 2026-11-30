-- Prove2me | Theorems.hex_bd.hex_dd.Thm_UpperTheory_V_KH_Chain_face_smul
-- name    : UpperTheory.V.KH.Chain.face_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:19:40.019349+00:00
-- url     : https://prove2.me/theorems/bddd6b29-f540-52f1-beda-b949f46f72e9
-- title:
--   Chain: face smul
-- statement:
--   The Chain construction uses the face smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/FaceDSingle.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/FaceDSingle.lean#L101-L103

import Mathlib
import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.KH

theorem UpperTheory.V.KH.Chain.face_smul {G P : Type} [Group G] [Preorder P] [MulAction G P]
    [CovariantClass G P (· • ·) (· < ·)] (p : ℕ) (i : Fin (p + 2)) (g : G)
    (c : Chain P (p + 1)) : Chain.face P p i (g • c) = g • Chain.face P p i c := by sorry
