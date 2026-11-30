-- Prove2me | Theorems.hex_66.hex_cb.Thm_GlobalTheory_HCF_automorphicFormsFiniteGL_of_core
-- name    : GlobalTheory.HCF.automorphicFormsFiniteGL_of_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:52:41.434057+00:00
-- url     : https://prove2.me/theorems/66cb9b92-2e44-51b6-8f0c-06b565829f84
-- title:
--   HCF: automorphic Forms Finite GL of core
-- statement:
--   The HCF construction uses the automorphic Forms Finite GL of core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraFinitenessAutomorphicGLOfEigen.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraFinitenessAutomorphicGLOfEigen.lean#L13-L31

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_e6.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalMatrixCoefficientSpanStatement
import Definitions.hex_65.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActsByScalarOnEigenformsStatement
import Definitions.hex_19.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFinitenessAutomorphicGLOfEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.HCF

theorem GlobalTheory.HCF.automorphicFormsFiniteGL_of_core (h : CoreFiniteGL) : GlobalTheory.Published.AutomorphicFormsFiniteGL := by sorry
