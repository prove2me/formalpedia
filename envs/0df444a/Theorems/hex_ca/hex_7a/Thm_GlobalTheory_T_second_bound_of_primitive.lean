-- Prove2me | Theorems.hex_ca.hex_7a.Thm_GlobalTheory_T_second_bound_of_primitive
-- name    : GlobalTheory.T.second_bound_of_primitive
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T08:53:10.086189+00:00
-- url     : https://prove2.me/theorems/ca7ab9d6-ee3a-5b4a-8aae-fd9142525a8c
-- title:
--   T: second bound of primitive
-- statement:
--   The T construction uses the second bound of primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SecondBoundOfPrimitiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SecondBoundOfPrimitiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondBoundOfPrimitive
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_bd.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondBoundOfPrimitiveStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.second_bound_of_primitive : (PrN → SerN → ∀ hL : GlobalTheory.Published.LocalLanglandsGL, ∀ cDep : ℝ, SeriesExistList hL cDep) := by sorry
