-- Prove2me | Theorems.hex_a3.hex_b9.Thm_UpperTheory_V_AlgebraTools_irred_iff_span
-- name    : UpperTheory.V.AlgebraTools.irred_iff_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T22:39:04.718164+00:00
-- url     : https://prove2.me/theorems/a3b9fe10-665d-5c8e-9270-f6ffc3cba5e6
-- title:
--   Algebra Tools: irred iff span
-- statement:
--   The Algebra Tools construction uses the irred iff span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IrredIffSpan.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IrredIffSpan.lean#L18-L27

import Mathlib
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_07.hex_ef.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpanMapRingHomEqTop
import Definitions.hex_85.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrreducibleOfSpanningMatrices
import Definitions.hex_25.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IrredIffSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct

theorem UpperTheory.V.AlgebraTools.irred_iff_span :
    ∀ {k K G : Type} [Field k] [IsAlgClosed k] [Field K] [Group G] {ι : Type} [Fintype ι] [DecidableEq ι] (φ : k →+* K) (ρ : G →* Matrix ι ι k), ((∀ N : Submodule k (ι → k), (∀ g, ∀ v ∈ N, (ρ g).mulVec v ∈ N) → N = ⊥ ∨ N = ⊤) ↔ Submodule.span k (Set.range ρ) = ⊤) ∧ (Submodule.span k (Set.range ρ) = ⊤ ↔ Submodule.span K (Set.range fun g => (ρ g).map φ) = ⊤) ∧ (Submodule.span K (Set.range fun g => (ρ g).map φ) = ⊤ → ∀ N : Submodule K (ι → K), (∀ g, ∀ v ∈ N, ((ρ g).map φ).mulVec v ∈ N) → N = ⊥ ∨ N = ⊤) := by sorry
