-- Prove2me | Theorems.hex_b6.hex_c2.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_relIndex
-- name    : Formalism.L2.PairingIndexBounds.Rec.gh_relIndex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:29:24.63326+00:00
-- url     : https://prove2.me/theorems/b6c21421-dcda-5bba-a37d-47234489296e
-- title:
--   Rec: gh rel Index
-- statement:
--   The Rec construction uses the gh rel Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L149-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L149-L224

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_fc.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_SqPowMulInvDivPowEqProdPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open IsDedekindDomain
variable {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
  {m n : Type}
variable [Fintype m] [Fintype n]

theorem Formalism.L2.PairingIndexBounds.Rec.gh_relIndex (hC : ClosChar) (hA : ApproxLow) (v : HeightOneSpectrum R) (I : Ideal R)
    {γ t π πb x y : R} {e : ℕ} {u : K} (hu : u = (algebraMap R K πb / algebraMap R K π) ^ e)
    (hγ0 : γ ≠ 0) (hγI : γ ∈ I) (ht : t ∉ v.asIdeal) (hto : ∀ c ∈ I, ∃ o : R, t * c = γ * o)
    (hπ0 : π ≠ 0) (hπb : πb ∉ v.asIdeal) (hcop : ∀ s : R, s ∉ v.asIdeal → IsCoprime s π)
    (hxy : x * (πb ^ e * πb ^ e) + y * (π ^ e * π ^ e) = 1)
    (Y₀ Y₁ Y₂ : Submodule R (Matrix m n K)) {d₁ d₂ : R} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hl₁ : LowB d₁ (Y₁ : Set (Matrix m n K))) (hl₂ : LowB d₂ (Y₂ : Set (Matrix m n K)))
    (h01 : ∀ z ∈ Y₀, (π * πb) ^ e • z ∈ Y₁) (h10 : ∀ z ∈ Y₁, (π * πb) ^ e • z ∈ Y₀)
    (h02 : ∀ z ∈ Y₀, (π * πb) ^ e • z ∈ Y₂) :
    (I • Y₂ ⊓ I • sMod u Y₀).toAddSubgroup.relIndex (I • Y₁ ⊓ I • sMod u Y₀).toAddSubgroup =
      (hatY v Y₂).relIndex (hatY v Y₁) := by sorry
