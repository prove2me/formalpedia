-- Prove2me | Theorems.hex_90.hex_a2.Thm_UpperTheory_V_X_frameOb
-- name    : UpperTheory.V.X.frameOb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:42:52.848485+00:00
-- url     : https://prove2.me/theorems/90a21ed8-025f-53a6-a8cc-82a3f21f4a4b
-- title:
--   X: frame Ob
-- statement:
--   The X construction uses the frame Ob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/HcFrameOb.lean#L250-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/HcFrameOb.lean#L250-L258

import Definitions.hex_32.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDefs
import Definitions.hex_62.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcFrameOb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.X
open UpperTheory.V.X.FrameOb

theorem UpperTheory.V.X.frameOb :
    ∀ {k Γ M : Type} [Field k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [AddCommGroup M] [Module k M] [Module.Finite k M] [TopologicalSpace M] [DiscreteTopology M] (F : Alg.Frame Γ) (ρ : Representation k Γ M), ContAction ρ → (∀ q, ∀ n ∈ F.N q, ρ (F.ψ q n) = 1) → Module.Finite k (H1 ρ) → Module.Finite k (H2 ρ) → (∀ v, Module.Finite k (H1 (ρ.comp (F.φ v)))) → (∀ q, Module.Finite k (H1 (ρ.comp (F.ψ q)))) → Module.Finite k (F.Ob ρ) ∧ finrank k (F.Ob ρ) + finrank k (H1 ρ) + ∑ q, finrank k (H1ur (ρ.comp (F.ψ q)) (F.N q)) = finrank k (shaF F ρ) + ∑ v, finrank k (H1 (ρ.comp (F.φ v))) + ∑ q, finrank k (H1 (ρ.comp (F.ψ q))) + finrank k (selF F ρ) := by sorry
