-- Prove2me | Theorems.hex_70.hex_bb.Thm_ModelDimension_Near_Prim_integral
-- name    : ModelDimension.Near.Prim.integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:22:59.177849+00:00
-- url     : https://prove2.me/theorems/70bb4fd8-ce17-498f-ae2e-7770debec0a2
-- title:
--   Prim: integral
-- statement:
--   The Prim construction uses the integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsLeftInv.lean#L76-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsLeftInv.lean#L76-L96

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open Formalism.L2.Pj Filter Topology
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {n r : ℕ}
variable {K : Type} [Field K] [Algebra V K] [IsFractionRing V K]
omit [IsDiscreteValuationRing V]

theorem ModelDimension.Near.Prim.integral {u : Matrix (Fin n) (Fin r) V} (hu : Prim u) (a : Fin r → K) (cv : Fin n → V)
    (h : (u.map (algebraMap V K)).mulVec a = fun j => algebraMap V K (cv j)) (i : Fin r) :
    a i ∈ (algebraMap V K).range := by sorry
