-- Prove2me | Theorems.hex_c8.hex_d9.Thm_Formalism_MainNotions_G_GLWeightTheory_lattice_stable_weight_separator
-- name    : Formalism.MainNotions.G.GLWeightTheory.lattice_stable_weight_separator
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:32:31.822683+00:00
-- url     : https://prove2.me/theorems/c8d9c491-5af6-5211-a1b5-5cb4923645bf
-- title:
--   GLWeight Theory: lattice stable weight separator
-- statement:
--   The GLWeight Theory construction uses the lattice stable weight separator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralEnvelopingPreservesSubmodule.lean#L103-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralEnvelopingPreservesSubmodule.lean#L103-L136

import Definitions.hex_14.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantDenominatorEllPBound
import Definitions.hex_24.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralEnvelopingPreservesSubmodule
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
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem Formalism.MainNotions.G.GLWeightTheory.lattice_stable_weight_separator [CharZero (KK O)] (E : GLOps n (KK O) V) {lam nu : Fin n → ℤ} (h : nu ≠ lam) :
    ∃ (T : Module.End (KK O) V) (g : (Fin n → ℤ) → ℤ), g lam = 1 ∧ g nu = 0 ∧
      (∀ mu, ∀ x ∈ weightSp E mu, T x = ((g mu : ℤ) : KK O) • x) ∧
      ∀ M : Submodule O V, UZStable (O := O) E M → ∀ x ∈ M, T x ∈ M := by sorry
