-- Prove2me | Theorems.hex_ae.hex_0b.Thm_GlobalTheory_Published_infinitesimalEquivalence_hyp_det
-- name    : GlobalTheory.Published.infinitesimalEquivalence_hyp_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:25:20.885353+00:00
-- url     : https://prove2.me/theorems/ae0b2c1b-320c-593f-b193-581c5f1394b6
-- title:
--   Published: infinitesimal Equivalence hyp det
-- statement:
--   The Published construction uses the infinitesimal Equivalence hyp det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsAdmissibleSubOfFiniteDimensional.lean#L194-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsAdmissibleSubOfFiniteDimensional.lean#L194-L199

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

theorem GlobalTheory.Published.infinitesimalEquivalence_hyp_det (ε : Fin n → Bool) :
    IsURepOn (UJset ε) (fun g => g.det • (1 : ℂ →L[ℂ] ℂ)) ∧ IsIrredOn (UJset ε) (fun g => g.det • (1 : ℂ →L[ℂ] ℂ)) ∧
      kFinVec ε (fun g => g.det • (1 : ℂ →L[ℂ] ℂ)) = ⊤ ∧
      IsGKHom ε (fun g => g.det • (1 : ℂ →L[ℂ] ℂ)) (fun g => g.det • (1 : ℂ →L[ℂ] ℂ))
        (LinearEquiv.refl ℂ _).toLinearMap := by sorry
