-- Prove2me | Theorems.hex_6e.hex_f7.Thm_GlobalTheory_GeomBijIso_injective_of_geomPts
-- name    : GlobalTheory.GeomBijIso.injective_of_geomPts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:37:20.356392+00:00
-- url     : https://prove2.me/theorems/6ef72d3e-3d6d-46ab-a67a-bf6601a75638
-- title:
--   Geom Bij Iso: injective of geom Pts
-- statement:
--   The Geom Bij Iso construction uses the injective of geom Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenIsoOfBijectiveGeom.lean#L31-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenIsoOfBijectiveGeom.lean#L31-L48

import Mathlib
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegrallyClosedInFractionFieldPowerSeries
import Definitions.hex_d7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIsoOfBijectiveGeom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.GeomBijIso

theorem GlobalTheory.GeomBijIso.injective_of_geomPts {K : Type} [Field K] [CharZero K] {X T : Scheme.{0}} (f : X ⟶ T)
    (q : T ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (hinj : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω],
      Function.Injective fun a : Spec (.of Ω) ⟶ X ↦ a ≫ f) :
    Function.Injective f := by sorry
