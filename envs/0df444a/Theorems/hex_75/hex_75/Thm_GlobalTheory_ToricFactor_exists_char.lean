-- Prove2me | Theorems.hex_75.hex_75.Thm_GlobalTheory_ToricFactor_exists_char
-- name    : GlobalTheory.ToricFactor.exists_char
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:54:20.940094+00:00
-- url     : https://prove2.me/theorems/75751f77-6fd8-50ec-bf7e-614c0bffb85f
-- title:
--   Toric Factor: exists char
-- statement:
--   The Toric Factor construction uses the exists char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L271-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L271-L292

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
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

theorem GlobalTheory.ToricFactor.exists_char {i : X.Tw} {M : ℕ} {ι : Type} [Fintype ι] {P : ι → PlE D.host} {d}
    (hA : SlopeTestRemainingChoices X i M ∅ P d) {T : ι → Prop}
    {Q : Finset (PlE D.host)} (hQ : ∀ v, v ∈ Q ↔ ∃ q, T q ∧ Over (P q) v) {A : Type} [CommGroup A] (u : ι → A)
    (hu : ∀ q, u q ^ (X.l i ^ M) = 1) (hT : ∀ q, ¬ T q → u q = 1) :
    ∃ ψ : X.RCG i Q →* A, ∀ g, ψ (X.art i Q g) = ∏ q, u q ^ (Multiplicative.toAdd (d q g)).val := by sorry
