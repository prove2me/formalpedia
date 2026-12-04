-- Prove2me | Theorems.hex_af.hex_89.Thm_GlobalTheory_Mem_Df_inner_eq_of_norm_sq
-- name    : GlobalTheory.Mem.Df.inner_eq_of_norm_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:54:10.616509+00:00
-- url     : https://prove2.me/theorems/af892a9d-5dd9-5b3d-a74b-181cdee89def
-- title:
--   Df: inner eq of norm sq
-- statement:
--   The Df construction uses the inner eq of norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InnerEqOfNormSq.lean#L15-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InnerEqOfNormSq.lean#L15-L50

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_66.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerEqOfNormSq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Df
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2
attribute [local instance] GlobalTheory.Mem.Col2.starE
set_option maxHeartbeats 1000000

theorem GlobalTheory.Mem.Df.inner_eq_of_norm_sq {K V E M : Type} [Field K] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup M] [Module K M] (σ : K →+* ℂ) (j : M →ₛₗ[σ] V) (hspan : Submodule.span ℂ (Set.range j) = ⊤) (k : K)
    (hk : (σ k).im ≠ 0) (e : V →ₗ[ℂ] E) (q : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hn : ∀ m, ((‖e (j m)‖ ^ 2 : ℝ) : ℂ) = q (j m) (j m))
    (y y' : V) : inner ℂ (e y) (e y') = q y y' := by sorry
