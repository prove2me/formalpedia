-- Prove2me | Theorems.hex_70.hex_8f.Thm_GlobalTheory_Published_AdmissibleClosure_irreducible
-- name    : GlobalTheory.Published.AdmissibleClosure.irreducible
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:16:23.555297+00:00
-- url     : https://prove2.me/theorems/708f935f-4a4f-58c1-b42e-68fa876821f3
-- title:
--   Admissible Closure: irreducible
-- statement:
--   The Admissible Closure construction uses the irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsAdmissibleSubOfFiniteDimensional.lean#L167-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsAdmissibleSubOfFiniteDimensional.lean#L167-L192

import Mathlib
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsKStableOnKFiniteVectors
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsAdmissibleSubOfFiniteDimensional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta Matrix
open GlobalTheory.SmoothGlob (lieSet)
open scoped ContDiff
open GlobalTheory GlobalTheory.Published
open GlobalTheory.GKModule
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.Published.AdmissibleClosure.irreducible (h : AdmissibleClosure) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hU : IsURepOn (UJset ε) σ) {V : Submodule ℂ H} (hV : IsGKSub ε σ V) (hA : IsAdmissibleSub ε σ V)
    (hirr : ∀ V' ≤ V, IsGKSub ε σ V' → V' = ⊥ ∨ V' = V) {W : Submodule ℂ H} (hc : IsClosed (W : Set H))
    (hle : W ≤ V.topologicalClosure) (hW : ∀ g ∈ UJset ε, ∀ w ∈ W, σ g w ∈ W) :
    W = ⊥ ∨ W = V.topologicalClosure := by sorry
