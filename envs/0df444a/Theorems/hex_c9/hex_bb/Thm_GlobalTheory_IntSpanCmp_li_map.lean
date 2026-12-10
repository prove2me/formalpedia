-- Prove2me | Theorems.hex_c9.hex_bb.Thm_GlobalTheory_IntSpanCmp_li_map
-- name    : GlobalTheory.IntSpanCmp.li_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T12:50:40.685002+00:00
-- url     : https://prove2.me/theorems/c9bb3567-2aa6-579c-b216-2845ec8bd7e5
-- title:
--   Int Span Cmp: li map
-- statement:
--   The Int Span Cmp construction uses the li map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralSpanIffPadicWeylDualLattice.lean#L95-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralSpanIffPadicWeylDualLattice.lean#L95-L104

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_ed.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralFormsStatement
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_0c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalTwSubK
import Definitions.hex_bf.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_TiedRec
import Definitions.hex_b7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralSpanIffPadicWeylDualLattice
import Theorems.hex_e9.hex_25.Thm_Formalism_HN_PlaceDecomposition_li_map
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IntegralityCompare
noncomputable section
open GlobalTheory GlobalTheory.IntSpanCmp
open MvPolynomial
variable {σ : Type}

theorem GlobalTheory.IntSpanCmp.li_map {ι K : Type} [Field K] [Module.Flat ℤ K] {e : ι → MvPolynomial σ ℤ}
    (he : LinearIndependent ℤ e) : LinearIndependent K (fun k => map (Int.castRingHom K) (e k)) := by sorry
