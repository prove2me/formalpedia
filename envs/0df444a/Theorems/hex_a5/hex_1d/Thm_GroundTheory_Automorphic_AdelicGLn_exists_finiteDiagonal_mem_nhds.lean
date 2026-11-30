-- Prove2me | Theorems.hex_a5.hex_1d.Thm_GroundTheory_Automorphic_AdelicGLn_exists_finiteDiagonal_mem_nhds
-- name    : GroundTheory.Automorphic.AdelicGLn.exists_finiteDiagonal_mem_nhds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:42:23.618488+00:00
-- url     : https://prove2.me/theorems/a51de8cc-5fff-5e55-ab00-afe0410b98f6
-- title:
--   Adelic GLn: exists finite Diagonal mem nhds
-- statement:
--   The Adelic GLn construction uses the exists finite Diagonal mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L326-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L326-L332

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
variable (K n)

theorem GroundTheory.Automorphic.AdelicGLn.exists_finiteDiagonal_mem_nhds {g : FiniteAdelicGL K n}
    (hg : Matrix.GeneralLinearGroup.det g = 1) {U : Set (FiniteAdelicGL K n)} (hU : U ∈ 𝓝 g) :
    ∃ γ : GL (Fin n) K, Matrix.GeneralLinearGroup.det γ = 1 ∧ finiteDiagonal K n γ ∈ U := by sorry
