-- Prove2me | Theorems.hex_c9.hex_6b.Thm_LateralTheory_EtaleFoundations_TwTorsPf_twF_map_mk
-- name    : LateralTheory.EtaleFoundations.TwTorsPf.twF_map_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:41:13.876827+00:00
-- url     : https://prove2.me/theorems/c96ba738-8b09-5fc4-85c8-0956ab5153d5
-- title:
--   Tw Tors Pf: tw F map mk
-- statement:
--   The Tw Tors Pf construction uses the tw F map mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwTorsPfR.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwTorsPfR.lean#L84-L88

import Definitions.hex_a4.hex_cc.Def_Development_EtaleCohomology_TateTwists_TwLocPfR
import Definitions.hex_c2.hex_0c.Def_Development_EtaleCohomology_TateTwists_TwTorsPfR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwTorsPf

theorem LateralTheory.EtaleFoundations.TwTorsPf.twF_map_mk {q : ℕ} (i : ℤ) {A B : CommRingCat.{0}} (φ : A ⟶ B) (ζ : Prim q A) :
    ((twF q i).map φ).hom (Submodule.Quotient.mk (Finsupp.single ζ 1)) =
      Submodule.Quotient.mk (Finsupp.single (ζ.map φ.hom) 1) := by sorry
