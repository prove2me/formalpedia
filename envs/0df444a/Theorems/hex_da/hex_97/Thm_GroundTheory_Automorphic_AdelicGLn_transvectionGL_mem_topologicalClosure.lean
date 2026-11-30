-- Prove2me | Theorems.hex_da.hex_97.Thm_GroundTheory_Automorphic_AdelicGLn_transvectionGL_mem_topologicalClosure
-- name    : GroundTheory.Automorphic.AdelicGLn.transvectionGL_mem_topologicalClosure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:42:20.431728+00:00
-- url     : https://prove2.me/theorems/da97392c-ef8d-58c7-a89d-c28ac6d2d2be
-- title:
--   Adelic GLn: transvection GL mem topological Closure
-- statement:
--   The Adelic GLn construction uses the transvection GL mem topological Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L85-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L85-L99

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

theorem GroundTheory.Automorphic.AdelicGLn.transvectionGL_mem_topologicalClosure (t : TransvectionStruct (Fin n) (FiniteAdeleRing (𝓞 K) K)) :
    transvectionGL (Fin n) _ t ∈ (rationalFiniteSL K n).topologicalClosure := by sorry
