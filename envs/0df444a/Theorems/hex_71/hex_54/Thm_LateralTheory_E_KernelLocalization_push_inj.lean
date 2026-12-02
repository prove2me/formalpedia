-- Prove2me | Theorems.hex_71.hex_54.Thm_LateralTheory_E_KernelLocalization_push_inj
-- name    : LateralTheory.E.KernelLocalization.push_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T16:15:25.886083+00:00
-- url     : https://prove2.me/theorems/71540f9b-9f12-557a-9c6e-86acee74d667
-- title:
--   Kernel Localization: push inj
-- statement:
--   The Kernel Localization construction uses the push inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BijOfIso.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BijOfIso.lean#L35-L46

import Definitions.hex_ce.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_PushColim
import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
import Definitions.hex_a0.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_BijOfIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf
open LateralTheory.E.LeafGhostCut LateralTheory.E.KillCokPf.Asm
open LateralTheory LateralTheory.E LateralTheory.E.KernelLocalization

theorem LateralTheory.E.KernelLocalization.push_inj (hC : Coprod) (q : ℕ) (i n : ℤ) {ι : Type} [Finite ι] (E : ι → CommRingCat.{0}) {Z : CommRingCat.{0}}
    (ψ : CommRingCat.of (∀ k, E k) ⟶ Z) (y : H (ZMod q) (sch.obj (Spec Z)) (tw q i) n)
    (hy : ∀ j, PP q i n (pushout.inl ψ (pr E j)) y = 0) : y = 0 := by sorry
