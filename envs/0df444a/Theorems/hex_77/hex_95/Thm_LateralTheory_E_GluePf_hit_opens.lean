-- Prove2me | Theorems.hex_77.hex_95.Thm_LateralTheory_E_GluePf_hit_opens
-- name    : LateralTheory.E.GluePf.hit_opens
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:25:17.030147+00:00
-- url     : https://prove2.me/theorems/77958485-513e-55be-993f-6f20f37cbbdd
-- title:
--   Glue Pf: hit opens
-- statement:
--   The Glue Pf construction uses the hit opens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluePf.lean#L160-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluePf.lean#L160-L182

import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
import Definitions.hex_50.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_GluePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
open LateralTheory LateralTheory.E LateralTheory.E.GluePf

theorem LateralTheory.E.GluePf.hit_opens (q : ℕ) (i n : ℤ) {A : Type} [CommRing A] [IsLocalRing A] {U Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of A)) (z : Ht q (sch.obj (pullback g (cpt A))) n i) (u : U ⟶ Y) [IsOpenImmersion u]
    (O : Y.Opens) (hO : (O : Set Y) = Set.range u) (h : Hit q i n g z u) :
    ∃ w : Ht q (sch.obj O) n i, pull _ (sch.map (pullback.fst g (cpt A) ∣_ O)) _ _ w =
      pull _ (sch.map (pullback.fst g (cpt A) ⁻¹ᵁ O).ι) _ _ z := by sorry
