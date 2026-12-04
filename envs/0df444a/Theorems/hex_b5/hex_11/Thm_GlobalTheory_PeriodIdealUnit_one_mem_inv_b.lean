-- Prove2me | Theorems.hex_b5.hex_11.Thm_GlobalTheory_PeriodIdealUnit_one_mem_inv_b
-- name    : GlobalTheory.PeriodIdealUnit.one_mem_inv_b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:31:42.56267+00:00
-- url     : https://prove2.me/theorems/b511e53b-4bba-539c-aa80-e09707600f38
-- title:
--   Period Ideal Unit: one mem inv b
-- statement:
--   The Period Ideal Unit construction uses the one mem inv b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NotDvdDifferent.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NotDvdDifferent.lean#L45-L47

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
noncomputable section
open GlobalTheory GlobalTheory.PeriodIdealUnit

theorem GlobalTheory.PeriodIdealUnit.one_mem_inv_b (D : D7) : (1 : D.host.E) ∈ D.host.AA0 := by sorry
