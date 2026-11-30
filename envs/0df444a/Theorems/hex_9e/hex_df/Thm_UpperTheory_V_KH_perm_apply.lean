-- Prove2me | Theorems.hex_9e.hex_df.Thm_UpperTheory_V_KH_perm_apply
-- name    : UpperTheory.V.KH.perm_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:57:24.501552+00:00
-- url     : https://prove2.me/theorems/9edffe88-8c61-4a23-ade5-fa329348b8bc
-- title:
--   KH: perm apply
-- statement:
--   The KH construction uses the perm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/FaceDSingle.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/FaceDSingle.lean#L24-L25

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

theorem UpperTheory.V.KH.perm_apply {G X : Type} [Group G] [MulAction G X] (g : G) (f : X →₀ ℤ) :
    perm G X g f = Finsupp.mapDomain (fun x : X => g • x) f := by sorry
