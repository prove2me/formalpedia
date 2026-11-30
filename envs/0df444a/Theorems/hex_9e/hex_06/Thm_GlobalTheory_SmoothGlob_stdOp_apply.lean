-- Prove2me | Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
-- name    : GlobalTheory.SmoothGlob.stdOp_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:29:34.750717+00:00
-- url     : https://prove2.me/theorems/9e06cffa-7afa-5020-a2ab-2ccbd9cd2d78
-- title:
--   Smooth Glob: std Op apply
-- statement:
--   The Smooth Glob construction uses the std Op apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/HasDRepIffHasDerivAt.lean#L53-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/HasDRepIffHasDerivAt.lean#L53-L53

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

theorem GlobalTheory.SmoothGlob.stdOp_apply (g : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : stdOp g v = g *ᵥ v := by sorry

attribute [defeq] GlobalTheory.SmoothGlob.stdOp_apply
