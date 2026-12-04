-- Prove2me | Theorems.hex_8a.hex_db.Thm_UpperTheory_V_Z_J_cjFacts
-- name    : UpperTheory.V.Z.J.cjFacts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:40:45.832921+00:00
-- url     : https://prove2.me/theorems/8adba19b-9d2d-5f0d-b9c0-6fd8d5293a4c
-- title:
--   J: cj Facts
-- statement:
--   The J construction uses the cj Facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/CrystallineCardinalities/CjFacts.lean#L138-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/CrystallineCardinalities/CjFacts.lean#L138-L214

import Definitions.hex_83.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_UnitStep
import Definitions.hex_af.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_OkFin
import Definitions.hex_4b.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_CjFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.Z.J
open UpperTheory.V.Z.J.ConjugationUpperEntries

theorem UpperTheory.V.Z.J.cjFacts :
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] [Algebra ℤ_[l] O] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] (t : D →* GL (Fin 3) O) (k : ℕ), (l : O) ≠ 0 → TriRep t → (∃ ρ : Representation ℤ D (Matrix (Fin 3) (Fin 3) (Ok l O k)), (∀ s X, ρ s X = cj k t s X) ∧ IsOpen (ρ.ker : Set D)) ∧ (∀ s, UpT (((t s)⁻¹ : GL (Fin 3) O) : Matrix (Fin 3) (Fin 3) O) ∧ ∀ i, (t s : Matrix (Fin 3) (Fin 3) O) i i * ((t s)⁻¹ : GL (Fin 3) O) i i = 1) ∧ (∀ s (X : Matrix (Fin 3) (Fin 3) (Ok l O k)), UpT X → UpT (cj k t s X) ∧ (∀ i, cj k t s X i i = X i i) ∧ ∀ i : Fin 2, cj k t s X i.castSucc i.succ = ((t s : Matrix (Fin 3) (Fin 3) O) i.castSucc i.castSucc * ((t s)⁻¹ : GL (Fin 3) O) i.succ i.succ) • X i.castSucc i.succ - ((t s : Matrix (Fin 3) (Fin 3) O) i.castSucc i.succ * ((t s)⁻¹ : GL (Fin 3) O) i.succ i.succ) • (X i.castSucc i.castSucc - X i.succ i.succ)) ∧ (∀ s (x : Ok l O k), cj k t s (Matrix.single 0 2 x) = Matrix.single 0 2 (((t s : Matrix (Fin 3) (Fin 3) O) 0 0 * ((t s)⁻¹ : GL (Fin 3) O) 2 2) • x)) ∧ ∀ Y : Matrix (Fin 3) (Fin 3) (Ok l O k), (∀ s, UpT (cj k t s Y - Y)) → UpT Y := by sorry
