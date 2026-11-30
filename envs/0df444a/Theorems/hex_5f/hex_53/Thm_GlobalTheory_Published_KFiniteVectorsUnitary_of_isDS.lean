-- Prove2me | Theorems.hex_5f.hex_53.Thm_GlobalTheory_Published_KFiniteVectorsUnitary_of_isDS
-- name    : GlobalTheory.Published.KFiniteVectorsUnitary.of_isDS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:24:50.063227+00:00
-- url     : https://prove2.me/theorems/5f53942d-62d5-5265-b9eb-dd8dc99d5aa1
-- title:
--   KFinite Vectors Unitary: of is DS
-- statement:
--   The KFinite Vectors Unitary construction uses the of is DS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsIrrKSubOfIsKTypeOf.lean#L111-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsIrrKSubOfIsKTypeOf.lean#L111-L119

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsKStableOnKFiniteVectors
import Definitions.hex_d8.hex_14.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIrrKSubOfIsKTypeOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.REAL (Jm Kset inG)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin IsKStableOn IsKTypeOf IsDS lowKSub UJset)
open Formalism.L2.Theta (SmoothVec dRep)
open GlobalTheory GlobalTheory.Published
open GlobalTheory.KFinVec
open GlobalTheory.Published.KFiniteVectorsUnitary
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.Published.KFiniteVectorsUnitary.of_isDS (h : KFiniteVectorsUnitary) {lam : Fin n → ℝ} (hσ : IsDS ε lam σ) :
    IsAdmissible ε σ ∧
    (∀ v : H, IsKFin ε σ v → AnalyticOnUJ ε fun g => σ g v) ∧
    Dense (kFinSub ε σ : Set H) ∧
    IsLieStable ε σ (kFinSub ε σ) ∧
    ∀ S : Submodule ℂ H, S ≤ kFinSub ε σ → IsLieStable ε σ S → S = ⊥ ∨ S = kFinSub ε σ := by sorry
