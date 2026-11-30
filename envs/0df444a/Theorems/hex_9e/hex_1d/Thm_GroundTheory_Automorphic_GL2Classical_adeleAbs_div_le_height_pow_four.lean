-- Prove2me | Theorems.hex_9e.hex_1d.Thm_GroundTheory_Automorphic_GL2Classical_adeleAbs_div_le_height_pow_four
-- name    : GroundTheory.Automorphic.GL2Classical.adeleAbs_div_le_height_pow_four
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:49:48.126815+00:00
-- url     : https://prove2.me/theorems/9e1d9a93-1efa-50a1-8f3a-110539fc3d0f
-- title:
--   GL2 Classical: adele Abs div le height pow four
-- statement:
--   The GL2 Classical construction uses the adele Abs div le height pow four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/GrowthReduction.lean#L300-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/GrowthReduction.lean#L300-L359

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm Reduction GroundTheory.Global GroundTheory.Global.IdeleGroup
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.GL2Classical.adeleAbs_div_le_height_pow_four {g b k : AdelicGLn.AdelicGL K 2} {γ : GL (Fin 2) K}
    (hb : b ∈ adelicBorel) (hk : k ∈ maxCompact) (h : diagonal K 2 γ * g = b * k) :
    adeleAbs ((b : Matrix (Fin 2) (Fin 2) 𝔸[K]) 0 0) / adeleAbs ((b : Matrix (Fin 2) (Fin 2) 𝔸[K]) 1 1) ≤
      (∏ w : InfinitePlace K, (2 : ℝ) ^ w.mult) *
        (∏ w : InfinitePlace K, (√((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) ^ w.mult) ^ 2 *
          AutomorphicForm.height g ^ 4 := by sorry
