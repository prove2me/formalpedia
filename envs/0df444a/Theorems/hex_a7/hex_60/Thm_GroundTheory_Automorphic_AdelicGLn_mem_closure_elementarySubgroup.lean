-- Prove2me | Theorems.hex_a7.hex_60.Thm_GroundTheory_Automorphic_AdelicGLn_mem_closure_elementarySubgroup
-- name    : GroundTheory.Automorphic.AdelicGLn.mem_closure_elementarySubgroup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:43:19.64526+00:00
-- url     : https://prove2.me/theorems/a76009f5-70c0-46e3-8dde-d161ecd0ddaa
-- title:
--   Adelic GLn: mem closure elementary Subgroup
-- statement:
--   The Adelic GLn construction uses the mem closure elementary Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L252-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L252-L307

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
variable {K n}

theorem GroundTheory.Automorphic.AdelicGLn.mem_closure_elementarySubgroup {g : FiniteAdelicGL K n}
    (hg : Matrix.GeneralLinearGroup.det g = 1) :
    g ∈ closure (elementarySubgroup (Fin n) (FiniteAdeleRing (𝓞 K) K) : Set (FiniteAdelicGL K n)) := by sorry
