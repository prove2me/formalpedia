-- Prove2me | Theorems.hex_d0.hex_59.Thm_GlobalTheory_Published_KFiniteVectorsUnitary_smoothVec_conj
-- name    : GlobalTheory.Published.KFiniteVectorsUnitary.smoothVec_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:25:14.285113+00:00
-- url     : https://prove2.me/theorems/d059f510-32ee-5b7c-9a84-8ca0e282b910
-- title:
--   KFinite Vectors Unitary: smooth Vec conj
-- statement:
--   The KFinite Vectors Unitary construction uses the smooth Vec conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsIrrKSubOfIsKTypeOf.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsIrrKSubOfIsKTypeOf.lean#L91-L95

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

theorem GlobalTheory.Published.KFiniteVectorsUnitary.smoothVec_conj [CompleteSpace H] (h : KFiniteVectorsUnitary) (hU : IsURepOn (UJset ε) σ)
    (hI : IsIrredOn (UJset ε) σ) {v : H} (hv : IsKFin ε σ v)
    {P G : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (hG : Pᴴ * Jm ε * P = G) :
    SmoothVec {X | Xᴴ * G + G * X = 0} (fun g => σ (P * g * P⁻¹)) v := by sorry
