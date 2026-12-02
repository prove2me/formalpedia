-- Prove2me | Theorems.hex_72.hex_46.Thm_LateralTheory_E_KernelLocalization_cover_bij
-- name    : LateralTheory.E.KernelLocalization.cover_bij
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T16:15:25.898351+00:00
-- url     : https://prove2.me/theorems/724616f7-22d8-5232-8c4b-ba498539c792
-- title:
--   Kernel Localization: cover bij
-- statement:
--   The Kernel Localization construction uses the cover bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BijOfIso.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BijOfIso.lean#L18-L25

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

theorem LateralTheory.E.KernelLocalization.cover_bij (hC : Coprod) (R : Type) [CommRing R] (F : Shv R) {ι : Type} {X : ι → Scheme.{0}} {S : Scheme.{0}}
    (π : ∀ j, X j ⟶ S) [IsIso (Sigma.desc π)] (n : ℤ) :
    Function.Bijective fun (x : H R (sch.obj S) F n) (j : ι) => pull R (sch.map (π j)) F n x := by sorry
