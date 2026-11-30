-- Prove2me | Theorems.hex_a0.hex_a6.Thm_GlobalTheory_T_span_image_semilinear_lattice_eq
-- name    : GlobalTheory.T.span_image_semilinear_lattice_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:37:17.536436+00:00
-- url     : https://prove2.me/theorems/a0a6bd6c-6fde-4bc1-997e-db9a2877f6ea
-- title:
--   T: span image semilinear lattice eq
-- statement:
--   The T construction uses the span image semilinear lattice eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanImageSemilinearLatticeEqStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanImageSemilinearLatticeEqStatement.lean#L6-L7

import Mathlib
import Definitions.hex_90.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanImageSemilinearLatticeEq
import Mathlib
import Definitions.hex_7a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanImageSemilinearLatticeEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.span_image_semilinear_lattice_eq : ∀ (K : Type) [Field K] [NumberField K] (O : Type) [CommRing O] [IsDomain O] (e : K →+* FractionRing O) (V V' : Type) [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module (FractionRing O) V'] [Module O V'] [IsScalarTower O (FractionRing O) V'] (iV : V →ₛₗ[e] V'), (∀ a : 𝓞 K, e (a : K) ∈ (algebraMap O (FractionRing O)).range) → ∀ S : Set V, Submodule.span O (iV '' (Submodule.span (𝓞 K) S : Set V)) = Submodule.span O (iV '' S) := by sorry
