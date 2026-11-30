-- Prove2me | Theorems.hex_cd.hex_05.Thm_UpperTheory_V_KH_permSplit
-- name    : UpperTheory.V.KH.permSplit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:19:42.215856+00:00
-- url     : https://prove2.me/theorems/cd058963-0a9a-456b-b521-ae397b3ef259
-- title:
--   KH: perm Split
-- statement:
--   The KH construction uses the perm Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/PermSplit.lean#L5-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/PermSplit.lean#L5-L63

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_88.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_PermSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH

theorem UpperTheory.V.KH.permSplit :
    ∀ (G X : Type) [Group G] [MulAction G X] (U V : SubMulAction G X), (∀ y, y ∈ V ↔ y ∉ U) →
      ∃ (f : permRep G U ⟶ permRep G X) (g : permRep G X ⟶ permRep G V),
        Function.Injective f.hom ∧ Function.Exact f.hom g.hom ∧ Function.Surjective g.hom := by sorry
