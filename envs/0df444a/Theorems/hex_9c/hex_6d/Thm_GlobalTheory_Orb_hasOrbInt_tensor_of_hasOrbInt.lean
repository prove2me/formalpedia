-- Prove2me | Theorems.hex_9c.hex_6d.Thm_GlobalTheory_Orb_hasOrbInt_tensor_of_hasOrbInt
-- name    : GlobalTheory.Orb.hasOrbInt_tensor_of_hasOrbInt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:13:18.202724+00:00
-- url     : https://prove2.me/theorems/9c6d65f7-83f0-5b82-bace-5de601a96a01
-- title:
--   Orb: has Orb Int tensor of has Orb Int
-- statement:
--   The Orb construction uses the has Orb Int tensor of has Orb Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasOrbIntTensorOfHasOrbInt.lean#L245-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasOrbIntTensorOfHasOrbInt.lean#L245-L262

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_92.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasOrbIntTensorOfHasOrbInt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.RestrMeas
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
open GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)} [Submodule.IsLattice E L]
  {μa : ∀ w, Measure (GArch σ J w)} {μf : ∀ v, Measure (GLoc σ J v)} {μ : Measure (GAd σ J)} {γ : GAd σ J}
  {dta : ∀ w, Measure (cent (projArch σ J w γ))} {dtf : ∀ v, Measure (cent (proj σ J v γ))} {dt : Measure (cent γ)}
  {fa : ∀ w, GArch σ J w → ℂ} {ff : ∀ v, GLoc σ J v → ℂ}

theorem GlobalTheory.Orb.hasOrbInt_tensor_of_hasOrbInt (hμ : IsRestrictedProd σ J L μa μf μ) (hdt : IsCentProd L γ dta dtf dt)
    [∀ w, (dta w).IsMulRightInvariant] [∀ v, (dtf v).IsMulRightInvariant]
    (h1 : ∀ᶠ v in cofinite, ff v = unitLoc σ J L v)
    (hK : ∀ᶠ v in cofinite, {x | x⁻¹ * proj σ J v γ * x ∈ stabLoc σ J L v} =
      (cent (proj σ J v γ) : Set (GLoc σ J v)) * (stabLoc σ J L v : Set (GLoc σ J v)))
    {ca : InfinitePlace F → ℂ} {cf : HeightOneSpectrum (𝓞 F) → ℂ}
    (ha : ∀ w, HasOrbInt (μa w) (projArch σ J w γ) (dta w) (fa w) (ca w))
    (hf : ∀ v, HasOrbInt (μf v) (proj σ J v γ) (dtf v) (ff v) (cf v)) :
    (∀ᶠ v in cofinite, cf v = 1) ∧ HasOrbInt μ γ dt (tensor σ J fa ff) ((∏ w, ca w) * ∏ᶠ v, cf v) := by sorry
