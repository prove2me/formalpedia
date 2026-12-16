-- Prove2me | Theorems.hex_7c.hex_e4.Thm_GlobalTheory_RoadE_ConjLat_twist_lattice
-- name    : GlobalTheory.RoadE.ConjLat.twist_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:04:01.715075+00:00
-- url     : https://prove2.me/theorems/7ce48819-7c87-50ce-9212-ab520ac8b07f
-- title:
--   Conj Lat: twist lattice
-- statement:
--   The Conj Lat construction uses the twist lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistLattice.lean#L234-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistLattice.lean#L234-L324

import Mathlib
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_0e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeDecompositionOfIdeleApprox
import Definitions.hex_af.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_d1.hex_a0.Thm_GlobalTheory_SS_Dil_tors
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HilbFam GlobalTheory.WpFam GlobalTheory.QFam ReciprocityTheory.ChartRestriction.L1
open scoped UpperHalfPlane nonZeroDivisors Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.RoadE GlobalTheory.RoadE.ConjLat

theorem GlobalTheory.RoadE.ConjLat.twist_lattice : ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra K E]
  (c : Ideal (OF E)) (y : (Af E)ˣ) (t : (Af K)ˣ) (𝔞 : FractionalIdeal (𝓞 K)⁰ K) (θ₀ κ₁ κ₂ : K)
  (Λ₀ Λ₁ : PeriodPair) (c₁ : ℂ) (τ₀ τ₁ : ℍ) (N : ℕ) [NeZero N] (A : GL (Fin 2) (ZMod N)) (n : ℕ)
  (L₀ : Lat (maximalRealSubfield E)),
  Module.finrank ℚ K = 2 → c ≠ ⊥ →
  GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport.IsLatOf ι 1 Λ₀ → IsTauOf Λ₀ 1 τ₀ → ι θ₀ = (τ₀ : ℂ) →
  GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport.IsInvIdealOf t 𝔞 → GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport.IsLatOf ι 𝔞 Λ₁ → IsTauOf Λ₁ c₁ τ₁ → ι κ₁ = c₁ * τ₁ → ι κ₂ = c₁ →
  (∀ x : Fin 2 → ZMod N, ∃ k k' : K, ι k = tors N τ₀ x ∧ ι k' = c₁ * tors N τ₁ (vmul x A) ∧ Tr t k k') →
  0 < n → HasLevel N L₀ →
  (∀ x : Fin 2 → maximalRealSubfield E, x ∈ L₀ ↔
    ∃ y' ∈ lattice c y, (n : E) * y' = ((x 0 : maximalRealSubfield E) : E) * algebraMap K E θ₀ + ((x 1 : maximalRealSubfield E) : E)) →
  ∀ x : Fin 2 → maximalRealSubfield E, x ∈ HilbFam.twist N L₀ (A : Matrix (Fin 2) (Fin 2) (ZMod N)) ↔
    ∃ y' ∈ lattice c (y * (GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport.upIdele K E t)⁻¹),
      (n : E) * y' = ((x 0 : maximalRealSubfield E) : E) * algebraMap K E κ₁ + ((x 1 : maximalRealSubfield E) : E) * algebraMap K E κ₂ := by sorry
