-- Prove2me | Theorems.hex_8a.hex_64.Thm_Formalism_L2_SG_Pf_IdBlocks2_TensIrr_commutant_scalar
-- name    : Formalism.L2.SG.Pf.IdBlocks2.TensIrr.commutant_scalar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T12:59:49.257863+00:00
-- url     : https://prove2.me/theorems/8a643d58-1b5a-588d-a373-0a783e772915
-- title:
--   Tens Irr: commutant scalar
-- statement:
--   The Tens Irr construction uses the commutant scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/DistinctWordsDistinctParameters.lean#L103-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/DistinctWordsDistinctParameters.lean#L103-L180

import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.TensIrr
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable (tens : (∀ i, V i) → W) (hin : ∀ x y, ⟪tens x, tens y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
  (hspan : Submodule.span ℂ (Set.range tens) = ⊤)
include hin hspan

theorem Formalism.L2.SG.Pf.IdBlocks2.TensIrr.commutant_scalar [FiniteDimensional ℂ W] [∀ i, FiniteDimensional ℂ (V i)] [∀ i, Nontrivial (V i)]
    {G : Type*} (H : Set G) (π : G → (W →ₗ[ℂ] W)) (hiso : ∀ s ∈ H, ∀ p q, ⟪π s p, π s q⟫_ℂ = ⟪p, q⟫_ℂ)
    (A : ∀ i, Set (V i →ₗ[ℂ] V i)) (hAiso : ∀ i, ∀ a ∈ A i, ∀ p q, ⟪a p, a q⟫_ℂ = ⟪p, q⟫_ℂ)
    (hAsurj : ∀ i, ∀ a ∈ A i, Function.Surjective a)
    (hAirr : ∀ i, ∀ S : Submodule ℂ (V i), (∀ a ∈ A i, ∀ x ∈ S, a x ∈ S) → S = ⊥ ∨ S = ⊤)
    (hlift : ∀ i, ∀ a ∈ A i, ∃ s ∈ H, ∀ x, π s (tens x) = tens (Function.update x i (a (x i))))
    (T : W →ₗ[ℂ] W) (hT : ∀ s ∈ H, ∀ w, T (π s w) = π s (T w)) :
    ∃ c : ℂ, ∀ w, T w = c • w := by sorry
