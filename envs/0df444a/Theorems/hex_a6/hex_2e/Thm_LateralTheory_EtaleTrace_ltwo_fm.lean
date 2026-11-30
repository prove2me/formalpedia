-- Prove2me | Theorems.hex_a6.hex_2e.Thm_LateralTheory_EtaleTrace_ltwo_fm
-- name    : LateralTheory.EtaleTrace.ltwo_fm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:41:50.659135+00:00
-- url     : https://prove2.me/theorems/a62efce1-4d29-5212-8617-bc7a6a39bc73
-- title:
--   Etale Trace: ltwo fm
-- statement:
--   The Etale Trace construction uses the ltwo fm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LTwoEpiPf.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LTwoEpiPf.lean#L8-L12

import Definitions.hex_c3.hex_78.Def_Development_EtaleCohomology_EtaleTrace_LTwoHPf
import Definitions.hex_a1.hex_92.Def_Development_EtaleCohomology_EtaleTrace_LTwoEpiPf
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
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.ltwo_fm (R : Type) [CommRing R] {X Y : Type} (g : X ⟶ Y) (x : X) :
    ((ModuleCat.free (ULift.{1} R)).map (uliftFunctor.{1}.map g)).hom
      (ModuleCat.freeMk (X := uliftFunctor.{1}.obj X) (ULift.up x)) =
      ModuleCat.freeMk (X := uliftFunctor.{1}.obj Y) (ULift.up (g x)) := by sorry
