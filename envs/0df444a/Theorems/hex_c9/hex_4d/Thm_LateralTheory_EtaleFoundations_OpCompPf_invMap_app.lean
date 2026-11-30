-- Prove2me | Theorems.hex_c9.hex_4d.Thm_LateralTheory_EtaleFoundations_OpCompPf_invMap_app
-- name    : LateralTheory.EtaleFoundations.OpCompPf.invMap_app
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:29:12.491136+00:00
-- url     : https://prove2.me/theorems/c94d304e-0571-5b06-bddb-4c1deb126be0
-- title:
--   Op Comp Pf: inv Map app
-- statement:
--   The Op Comp Pf construction uses the inv Map app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCohomologyOperationCompOfImageSpec.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCohomologyOperationCompOfImageSpec.lean#L43-L46

import Definitions.hex_2c.hex_09.Def_Development_EtaleCohomology_TateTwists_EtaleCochainSemilinearMapCompCompatible
import Definitions.hex_db.hex_b3.Def_Development_EtaleCohomology_TateTwists_EtaleCohomologyOperationCompOfImageSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
open LateralTheory.EtaleFoundations.OpCompPf

theorem LateralTheory.EtaleFoundations.OpCompPf.invMap_app {S R : Type} [CommRing S] [CommRing R] {I : Cx S} {J : Cx R} (ρ : SemiMap I J)
    (hb : ∀ (U : Scheme.{0}) (s : ℤ), Function.Bijective (ρ.app U s)) (U : Scheme.{0}) (s : ℤ) (a : Sec (J.X s) U) :
    ρ.app U s ((invMap ρ hb).app U s a) = a := by sorry
