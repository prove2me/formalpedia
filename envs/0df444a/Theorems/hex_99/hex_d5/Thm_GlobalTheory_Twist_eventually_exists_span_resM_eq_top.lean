-- Prove2me | Theorems.hex_99.hex_d5.Thm_GlobalTheory_Twist_eventually_exists_span_resM_eq_top
-- name    : GlobalTheory.Twist.eventually_exists_span_resM_eq_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:09:54.722133+00:00
-- url     : https://prove2.me/theorems/99d5b0e1-8890-56b2-8efd-fab818d55205
-- title:
--   Twist: eventually exists span res M eq top
-- statement:
--   The Twist construction uses the eventually exists span res M eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsGloballyGeneratedIffGeneratingSections.lean#L337-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsGloballyGeneratedIffGeneratingSections.lean#L337-L356

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM germ_resM)
open GlobalTheory
open QCoh Twist
variable {X : Scheme.{0}} {L M : LB X} {F : X.Modules}

theorem GlobalTheory.Twist.eventually_exists_span_resM_eq_top [CompactSpace X] [QuasiSeparatedSpace X]
    [IsFiniteQC F] (hL : L.IsLB) {d : ℤ} (σ : LB.Sec (lbZPow L d))
    (hσ : IsAffineOpen (nonzeroLocus σ)) (r : ℤ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℤ, r + k * d = n → ∃ (m : ℕ) (a : Fin m → Γ(twistZ F L n, ⊤)),
      Submodule.span Γ(X, nonzeroLocus σ)
        (Set.range fun j => resM _ (le_top : nonzeroLocus σ ≤ ⊤) (a j)) = ⊤ := by sorry
