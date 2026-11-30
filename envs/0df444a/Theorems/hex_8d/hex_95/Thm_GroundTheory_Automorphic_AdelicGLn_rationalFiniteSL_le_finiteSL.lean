-- Prove2me | Theorems.hex_8d.hex_95.Thm_GroundTheory_Automorphic_AdelicGLn_rationalFiniteSL_le_finiteSL
-- name    : GroundTheory.Automorphic.AdelicGLn.rationalFiniteSL_le_finiteSL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:42:15.076133+00:00
-- url     : https://prove2.me/theorems/8d95d328-16fb-56de-8180-e815a7f6645e
-- title:
--   Adelic GLn: rational Finite SL le finite SL
-- statement:
--   The Adelic GLn construction uses the rational Finite SL le finite SL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L68-L70

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_03.hex_05.Def_GroundTheory_AutomorphicForms_StrongApproximationSLElementary
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AdelicGLn
variable (K : Type*) [Field K] [NumberField K]
variable (n : ℕ)

theorem GroundTheory.Automorphic.AdelicGLn.rationalFiniteSL_le_finiteSL : rationalFiniteSL K n ≤ finiteSL K n := by sorry
