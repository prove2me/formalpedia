-- Prove2me | Theorems.hex_cf.hex_df.Thm_GroundTheory_Automorphic_GL2Classical_constantTerm_realEmb_mul_finEmb
-- name    : GroundTheory.Automorphic.GL2Classical.constantTerm_realEmb_mul_finEmb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:29:36.389327+00:00
-- url     : https://prove2.me/theorems/cfdf3076-4b1a-5e7b-8ba2-51eba07c0c42
-- title:
--   GL2 Classical: constant Term real Emb mul fin Emb
-- statement:
--   The GL2 Classical construction uses the constant Term real Emb mul fin Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ConstantTerm.lean#L299-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ConstantTerm.lean#L299-L339

import Mathlib
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]
variable {N} {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.constantTerm_realEmb_mul_finEmb {φ : AdelicGL ℚ 2 → ℂ} (hφ : IsWeightLevel N k φ)
    (h : GL (Fin 2) ℝ) {w : FiniteAdelicGL ℚ 2} (hw : w ∈ integralFiniteGL ℚ 2) :
    constantTerm 1 φ (realEmb h * finEmb ℚ 2 w) =
      levelConstant N • ∫ t in (0 : ℝ)..N, φ (realEmb (unipReal t * h) * finEmb ℚ 2 w) := by sorry
