-- Prove2me | Theorems.hex_d5.hex_b4.Thm_Formalism_MainNotions_G_GLWeightTheory_extremal_projector_lattice_scaled_mem
-- name    : Formalism.MainNotions.G.GLWeightTheory.extremal_projector_lattice_scaled_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:40:49.692217+00:00
-- url     : https://prove2.me/theorems/d5b45cd5-6d1f-54af-8666-bfbdd6df11d2
-- title:
--   GLWeight Theory: extremal projector lattice scaled mem
-- statement:
--   The GLWeight Theory construction uses the extremal projector lattice scaled mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExtremalProjectorLatticeScaledMem.lean#L96-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExtremalProjectorLatticeScaledMem.lean#L96-L115

import Definitions.hex_7b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DvrFractionFieldCharZeroPrime
import Definitions.hex_e1.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExtremalProjectorLatticeScaledMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {p : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem Formalism.MainNotions.G.GLWeightTheory.extremal_projector_lattice_scaled_mem (S : UniformizedDVR p O) (hp : p.Prime) {E : GLOps n (KK O) V} (hs : OperatorsShiftWeightsByRoots E)
    {M : Submodule O V} (hM : UZStable (O := O) E M) (L : ℕ)
    (hL : ∀ (k : ℕ) (a b : Fin n), a ≠ b → weightSp E 0 ≠ ⊥ → weightSp E ((k : ℤ) • rootW a b) ≠ ⊥ → k ≤ L)
    (ord : List (Fin n × Fin n)) (hord : ∀ ab ∈ ord, ab.1 < ab.2) (T : ℕ) (y : V) (hy : y ∈ M)
    (hy0 : y ∈ weightSp E 0) :
    ((p : O) ^ (ord.length * deF p n L)) • pp E 0 ord T y ∈ M ∧ pp E 0 ord T y ∈ weightSp E 0 := by sorry
