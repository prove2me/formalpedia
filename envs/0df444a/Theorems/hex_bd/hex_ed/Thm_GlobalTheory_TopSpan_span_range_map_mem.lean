-- Prove2me | Theorems.hex_bd.hex_ed.Thm_GlobalTheory_TopSpan_span_range_map_mem
-- name    : GlobalTheory.TopSpan.span_range_map_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:17:20.374381+00:00
-- url     : https://prove2.me/theorems/bded0699-1ef9-5d62-92e1-cd764ab347fd
-- title:
--   Top Span: span range map mem
-- statement:
--   The Top Span construction uses the span range map mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowLevelFormsSpanDefiniteMultiplicitySpace.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowLevelFormsSpanDefiniteMultiplicitySpace.lean#L15-L18

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_ce.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AvgLevel
import Definitions.hex_0c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterSpaceCoordsIffLevelActsByCharStatement
import Definitions.hex_26.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalLevelFormMemFaceLevelMultiplicityStatement
import Definitions.hex_5a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrincipalLevelFormOfFaceLevelMultiplicityStatement
import Definitions.hex_ee.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalLevelFormMemSpanAdelicRationalFormsStatement
import Definitions.hex_35.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowLevelFormsSpanDefiniteMultiplicitySpace
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
open GlobalTheory GlobalTheory.TopSpan

theorem GlobalTheory.TopSpan.span_range_map_mem {M N ι : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] (f : M →ₗ[ℂ] N)
    (g : ι → M) {y : M} (hy : y ∈ Submodule.span ℂ (Set.range g)) : f y ∈ Submodule.span ℂ (Set.range fun i => f (g i)) := by sorry
