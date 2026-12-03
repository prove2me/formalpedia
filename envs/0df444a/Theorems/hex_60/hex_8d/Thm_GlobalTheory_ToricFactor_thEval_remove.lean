-- Prove2me | Theorems.hex_60.hex_8d.Thm_GlobalTheory_ToricFactor_thEval_remove
-- name    : GlobalTheory.ToricFactor.thEval_remove
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:38:22.219002+00:00
-- url     : https://prove2.me/theorems/608d7846-96af-457b-9949-1d4527e15042
-- title:
--   Toric Factor: th Eval remove
-- statement:
--   The Toric Factor construction uses the th Eval remove property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L209-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L209-L269

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.ToricFactor
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X}

theorem GlobalTheory.ToricFactor.thEval_remove (h10 : adm10 X) {i : X.Tw} (hi : X.NonzeroIndexPlace i) {M : ℕ} {ι : Type} [DecidableEq ι]
    {P : ι → PlE D.host} {d}
    (hA : SlopeTestRemainingChoices X i M ∅ P d) (lam : X.abelian₂ i) {s : ℤ} (hs : SOk X i lam s) (σ : ι → GE N)
    (hσ : ∀ q, IsFrob (N.plOm.1 (P q)) (normV (P q)) (σ q)) (k : ℕ) (T : ι → Prop) (Q₀ : Finset (PlE D.host))
    (hQ₀ : ∀ v, v ∈ Q₀ ↔ ∃ q, T q ∧ Over (P q) v) (ψ₀ : X.RCG i Q₀ →* (X.Ok i k)ˣ) (W : Finset ι) :
    (∀ q ∈ W, ¬ T q) → ∀ (Q : Finset (PlE D.host)), (∀ v, v ∈ Q ↔ ∃ q, (T q ∨ q ∈ W) ∧ Over (P q) v) →
      ∀ ψ : X.RCG i Q →* (X.Ok i k)ˣ, (∀ g, ψ (X.art i Q g) = ψ₀ (X.art i Q₀ g)) →
      thEval X i Q lam k ψ = (∏ q ∈ W,
        eq' (kMap X i k (algebraMap (X.O i) (FractionRing (X.O i)) (X.Xv i lam (P q))) *
                algebraMap (X.Ok i k) (FractionRing (X.Ok i k))
                  ((ψ₀ (X.art i Q₀ (σ q)) : (X.Ok i k)ˣ) : X.Ok i k))
              (((normV (P q) : ℕ) : FractionRing (X.Ok i k)) ^ (-s)) (normV (P q))) * thEval X i Q₀ lam k ψ₀ := by sorry
