-- Prove2me | Theorems.hex_63.hex_85.Thm_GlobalTheory_CompanionTheory_Ggeo_unit_of_local_hom_charZero_nf
-- name    : GlobalTheory.CompanionTheory.Ggeo.unit_of_local_hom_charZero_nf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:20:10.455141+00:00
-- url     : https://prove2.me/theorems/63857727-8c00-526e-b03d-d78737a1b9bd
-- title:
--   Ggeo: unit of local hom char Zero nf
-- statement:
--   The Ggeo construction uses the unit of local hom char Zero nf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalHomCharZeroUnits.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalHomCharZeroUnits.lean#L11-L24

import Mathlib
import Definitions.hex_64.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalHomCharZeroUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo

theorem GlobalTheory.CompanionTheory.Ggeo.unit_of_local_hom_charZero_nf : ∀ (O F L K : Type) [CommRing O] [Field F] [NumberField F] [CommRing L] [Field K] [CharZero K] (β : O →+* F) (θ : O →+* L) (ρ : L →+* K), IsLocalHom ρ → (∀ a, β a = 0 → θ a = 0) → ∀ b, β b ≠ 0 → IsUnit (θ b) := by sorry
