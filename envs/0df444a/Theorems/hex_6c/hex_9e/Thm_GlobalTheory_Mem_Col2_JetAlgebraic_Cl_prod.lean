-- Prove2me | Theorems.hex_6c.hex_9e.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_Cl_prod
-- name    : GlobalTheory.Mem.Col2.JetAlgebraic.Cl.prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:43:37.607787+00:00
-- url     : https://prove2.me/theorems/6c9ee857-4f56-5f0e-9a70-b7ee1de34955
-- title:
--   Cl: prod
-- statement:
--   The Cl construction uses the prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VacuumEntireAndNormalizedJetsAlgebraic.lean#L79-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VacuumEntireAndNormalizedJetsAlgebraic.lean#L79-L86

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_dd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilOThZeroTriv
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_1d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefInTranslate
import Definitions.hex_9a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicTaylorTorsionTranslateEvenTheta
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_8a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaTorsionTranslates
import Definitions.hex_90.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAtZeroReindexEqTaylorCoefficient
import Definitions.hex_03.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraic
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.JetAlgebraic
open Formalism.MainNotions.TaylorLogMetric GlobalTheory.ThetaAlgebraic Formalism.L2.Th1.H
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type}
variable {S : Set (V → ℂ)} {v : ι → V}

theorem GlobalTheory.Mem.Col2.JetAlgebraic.Cl.prod {α : Type} (s : Finset α) (F : α → V → ℂ) (h : ∀ a ∈ s, Cl S (F a)) :
    Cl S (fun z => ∏ a ∈ s, F a z) := by sorry
