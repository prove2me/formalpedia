-- Prove2me | Theorems.hex_79.hex_f7.Thm_GlobalTheory_AutGrowth_uniform_growth_of_autForm
-- name    : GlobalTheory.AutGrowth.uniform_growth_of_autForm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:34:48.899375+00:00
-- url     : https://prove2.me/theorems/79f77308-8366-5f80-92cd-48098f4f633a
-- title:
--   Aut Growth: uniform growth of aut Form
-- statement:
--   The Aut Growth construction uses the uniform growth of aut Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFormGLUniformModerateGrowth.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFormGLUniformModerateGrowth.lean#L12-L23

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_a9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormEqOwnRealLieSmoothingStatement
import Definitions.hex_16.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothingGrowthExponentStatement
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordEqSmoothingOfReproducedStatement
import Definitions.hex_8c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLUniformModerateGrowth
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction

theorem GlobalTheory.AutGrowth.uniform_growth_of_autForm : GlobalTheory.Published.AutomorphicFormsFiniteGL → ∀ (E : Type) [Field E]
    [NumberField E] [IsTotallyComplex E] (a : ℕ) (φ : Sm E a), IsAutForm φ → ∃ N : ℕ, ∀ l : List (Lie E a),
    ∃ C : ℝ, ∀ y, ‖((l.map (lie E a)).prod φ).1 (infGL E a y)‖ ≤ C * height y ^ N := by sorry
