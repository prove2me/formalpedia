-- Prove2me | Theorems.hex_5f.hex_ba.Thm_GlobalTheory_KFinVec_isIrrKSub_of_isKTypeOf
-- name    : GlobalTheory.KFinVec.isIrrKSub_of_isKTypeOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:31:52.044703+00:00
-- url     : https://prove2.me/theorems/5fba4545-b491-55b3-922f-3d8f8b61e2d6
-- title:
--   KFin Vec: is Irr KSub of is KType Of
-- statement:
--   The KFin Vec construction uses the is Irr KSub of is KType Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsIrrKSubOfIsKTypeOf.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsIrrKSubOfIsKTypeOf.lean#L51-L56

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
open GlobalTheory GlobalTheory.KFinVec
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.KFinVec.isIrrKSub_of_isKTypeOf {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {Λ : Fin n → ℝ}
    {S : Submodule ℂ H} (h : IsKTypeOf ε σ Λ S) : IsIrrKSub ε σ S := by sorry
