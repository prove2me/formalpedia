-- Prove2me | Theorems.hex_b1.hex_3d.Thm_LateralTheory_EtaleTrace_freeGen_nat
-- name    : LateralTheory.EtaleTrace.freeGen_nat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:41:31.383326+00:00
-- url     : https://prove2.me/theorems/b13dff33-4408-55bd-9e5f-49e363b091e8
-- title:
--   Etale Trace: free Gen nat
-- statement:
--   The Etale Trace construction uses the free Gen nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TorsionH0PointOfTwistCoverCocycle.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TorsionH0PointOfTwistCoverCocycle.lean#L8-L17

import Definitions.hex_63.hex_77.Def_Development_EtaleCohomology_EtaleTrace_TorsionH0PointOfLocalTwist
import Definitions.hex_c7.hex_51.Def_Development_EtaleCohomology_EtaleTrace_TorsionH0PointOfTwistCoverCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC CochainComplex.HomComplex Opposite
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.freeGen_nat (R : Type) [CommRing R] (P : PSh) {V U : Scheme.{0}} (g : V ⟶ U) (x : P.obj (op U)) :
    Sec.res g (freeGen R P U x) = freeGen R P V (P.map g.op x) := by sorry
