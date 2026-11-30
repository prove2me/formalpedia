-- Prove2me | Theorems.hex_da.hex_f3.Thm_GroundTheory_Automorphic_GL2Classical_conj_unipFin_mem
-- name    : GroundTheory.Automorphic.GL2Classical.conj_unipFin_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:29:11.829129+00:00
-- url     : https://prove2.me/theorems/daf33a83-1168-5632-85d1-83b4dec0ed0a
-- title:
--   GL2 Classical: conj unip Fin mem
-- statement:
--   The GL2 Classical construction uses the conj unip Fin mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ConstantTerm.lean#L225-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ConstantTerm.lean#L225-L266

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
variable {N}

theorem GroundTheory.Automorphic.GL2Classical.conj_unipFin_mem {w : FiniteAdelicGL ℚ 2} (hw : w ∈ integralFiniteGL ℚ 2) {y : 𝔸f}
    (hy : y ∈ levelIdeal N) : w⁻¹ * unipFin y * w ∈ Gamma0Level N := by sorry
