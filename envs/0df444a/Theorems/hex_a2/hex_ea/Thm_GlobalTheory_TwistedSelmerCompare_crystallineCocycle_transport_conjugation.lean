-- Prove2me | Theorems.hex_a2.hex_ea.Thm_GlobalTheory_TwistedSelmerCompare_crystallineCocycle_transport_conjugation
-- name    : GlobalTheory.TwistedSelmerCompare.crystallineCocycle_transport_conjugation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:45:16.504025+00:00
-- url     : https://prove2.me/theorems/a2eaefa3-14a2-4f03-8905-e3ecf3bef3d9
-- title:
--   Twisted Selmer Compare: crystalline Cocycle transport conjugation
-- statement:
--   The Twisted Selmer Compare construction uses the crystalline Cocycle transport conjugation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CrystallineCocycleTransportConjugation.lean#L37-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CrystallineCocycleTransportConjugation.lean#L37-L68

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_76.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TwistedTriples
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistedSelmerCompare

theorem GlobalTheory.TwistedSelmerCompare.crystallineCocycle_transport_conjugation {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K₁ K₂ L₁ L₂ : FinExt l)
    (θ : ↥(GK K₂) →* ↥(GK K₁)) (hθ : Continuous θ) (σ : GQ l)
    (hσ : ∀ g : ↥(GK K₂), (g : GQ l) = σ * (θ g : GQ l) * σ⁻¹) {k : ℕ}
    (M₁ : ↥(GK K₁) →* Matrix (Fin k) (Fin k) ↥L₁.1) (M₂ : ↥(GK K₂) →* Matrix (Fin k) (Fin k) ↥L₂.1)
    (p : ↥L₁.1 →ₗ[ℚ_[l]] ↥L₂.1)
    (hp : ∀ g (v : Fin k → ↥L₁.1), (fun j => p ((M₁ (θ g)).mulVec v j)) = (M₂ g).mulVec fun j => p (v j))
    (c : ↥(GK K₁) → Fin k → ↥L₁.1) (hc : c ∈ finiteCocycles (P.PD K₁) (matRep M₁)) :
    (fun g j => p (c (θ g) j)) ∈ finiteCocycles (P.PD K₂) (matRep M₂) := by sorry
