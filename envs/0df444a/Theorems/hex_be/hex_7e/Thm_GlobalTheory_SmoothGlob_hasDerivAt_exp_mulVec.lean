-- Prove2me | Theorems.hex_be.hex_7e.Thm_GlobalTheory_SmoothGlob_hasDerivAt_exp_mulVec
-- name    : GlobalTheory.SmoothGlob.hasDerivAt_exp_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:59:29.791588+00:00
-- url     : https://prove2.me/theorems/be7ef57e-4c8a-5c8d-a48a-36a63df32a1e
-- title:
--   Smooth Glob: has Deriv At exp mul Vec
-- statement:
--   The Smooth Glob construction uses the has Deriv At exp mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/HasDRepIffHasDerivAt.lean#L56-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/HasDRepIffHasDerivAt.lean#L56-L65

import Mathlib
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta Matrix Filter
open scoped Topology
open GlobalTheory GlobalTheory.SmoothGlob
variable {n : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.SmoothGlob.hasDerivAt_exp_mulVec (X : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) *ᵥ v) (X *ᵥ v) 0 := by sorry
