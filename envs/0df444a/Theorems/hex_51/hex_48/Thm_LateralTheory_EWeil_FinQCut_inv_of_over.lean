-- Prove2me | Theorems.hex_51.hex_48.Thm_LateralTheory_EWeil_FinQCut_inv_of_over
-- name    : LateralTheory.EWeil.FinQCut.inv_of_over
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:32:25.68013+00:00
-- url     : https://prove2.me/theorems/5148e00e-5c27-5e81-822f-67b1c19569fe
-- title:
--   Fin QCut: inv of over
-- statement:
--   The Fin QCut construction uses the inv of over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/FinQCut.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/FinQCut.lean#L10-L15

import Definitions.hex_f1.hex_da.Def_Development_EtaleCohomology_WeilConjectures_FermatCount
import Definitions.hex_6e.hex_02.Def_Development_EtaleCohomology_KummerTheory_AdicLimPf
import Definitions.hex_3b.hex_19.Def_Development_EtaleCohomology_WeilConjectures_FinQCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp)
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.FinQCut

theorem LateralTheory.EWeil.FinQCut.inv_of_over {q : ℕ} {A : Type} [CommRing A] (hq : IsUnit (q : A)) {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of A)) : Inv q (sch.obj X) := by sorry
