-- Prove2me | Theorems.hex_8b.hex_79.Thm_GroundTheory_Automorphic_AdelicGLn_mem_finiteSL
-- name    : GroundTheory.Automorphic.AdelicGLn.mem_finiteSL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:16:32.131563+00:00
-- url     : https://prove2.me/theorems/8b79493d-8d42-58fc-8b5a-468cf1ce67d7
-- title:
--   Adelic GLn: mem finite SL
-- statement:
--   The Adelic GLn construction uses the mem finite SL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L61-L63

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

theorem GroundTheory.Automorphic.AdelicGLn.mem_finiteSL {g : FiniteAdelicGL K n} :
    g ∈ finiteSL K n ↔ Matrix.GeneralLinearGroup.det g = 1 := by sorry
