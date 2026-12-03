-- Prove2me | Theorems.hex_ca.hex_3a.Thm_UpperTheory_V_Pa_Core_pmDim
-- name    : UpperTheory.V.Pa.Core.pmDim
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T03:50:07.057013+00:00
-- url     : https://prove2.me/theorems/ca3a91cf-495e-59cd-909f-63fb7b1ddada
-- title:
--   Core: pm Dim
-- statement:
--   The Core construction uses the pm Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/PmDimQuot.lean#L99-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/PmDimQuot.lean#L99-L149

import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
import Definitions.hex_11.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_YPrime
import Definitions.hex_2c.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplLift
import Definitions.hex_db.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplFlat
import Mathlib
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplModfree
import Definitions.hex_06.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCmPatch
import Definitions.hex_30.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplMap
import Definitions.hex_43.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_PmDimQuot
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Core
open scoped TensorProduct

theorem UpperTheory.V.Pa.Core.pmDim :
    ∀ (Λ R σ : Type) [CommRing Λ] [IsNoetherianRing Λ] [CommRing R] [IsNoetherianRing R] [Fintype σ] (c : Λ →+* R) (y : σ → R) (f : R) (ii : Ideal R) (X : Type) [AddCommGroup X] [Module R X] [Module Λ X] [Module.Free Λ X] [Module.Finite Λ X] (P : PMod y f ii X) (q : Ideal R) (d : ℕ) (La B : Type) [CommRing La] [IsLocalRing La] [Algebra Λ La] [CommRing B] [IsLocalRing B] [Algebra P.BB B], (∀ (a : Λ) (x : X), a • x = c a • x) → q.IsPrime → f ∉ q → (∀ a, y a ∈ q) → IsCplAt Λ (q.comap c) La → IsRegularLocalRing La → ringKrullDim La = d → IsCplAt P.BB (q.map (algebraMap R P.BB)) B → ∀ Z ∈ (Module.annihilator B (B ⊗[P.BB] P.MM)).minimalPrimes, ringKrullDim (B ⧸ Z) = ((d + Fintype.card σ : ℕ) : WithBot ℕ∞) := by sorry
