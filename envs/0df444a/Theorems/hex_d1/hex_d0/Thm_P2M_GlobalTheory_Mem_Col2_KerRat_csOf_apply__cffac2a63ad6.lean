-- Prove2me | Theorems.hex_d1.hex_d0.Thm_P2M_GlobalTheory_Mem_Col2_KerRat_csOf_apply__cffac2a63ad6
-- name    : P2M_GlobalTheory_Mem_Col2_KerRat_csOf_apply__cffac2a63ad6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:09.008708+00:00
-- url     : https://prove2.me/theorems/d1d0febb-6a40-5ae4-83d4-c9c5a5ad8f7a
-- title:
--   P2 M Global Theory Mem Col2 Ker Rat cs Of apply  cffac2a63ad6: P2 M Global Theory Mem Col2 Ker Rat cs Of apply  cffac2a63ad6
-- statement:
--   The P2 M Global Theory Mem Col2 Ker Rat cs Of apply  cffac2a63ad6 construction uses the P2 M Global Theory Mem Col2 Ker Rat cs Of apply  cffac2a63ad6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KernelAtPointPenultimateStepFirstCoupledKernel.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KernelAtPointPenultimateStepFirstCoupledKernel.lean#L53-L56

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowerEmbF
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RightTranslationActionApply
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
import Theorems.hex_38.hex_4e.Thm_P2M_GlobalTheory_ColPeriod_csOf_apply__a0ff0b31d2a8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.KerRat
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep GlobalTheory.GO
open GlobalTheory.LvT.Built (kAt)

theorem P2M_GlobalTheory_Mem_Col2_KerRat_csOf_apply__cffac2a63ad6 {K M M' : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K) (h : S.Ok) (s : S.Sec) [AddCommGroup M]
    [Module K M] [AddCommGroup M'] [Module K M'] (B : S.D → (M →ₗ[K] M' →ₗ[K] K)) (x : M) (y : M') :
    S.csOf h s B x y = S.csOf h s fun d => B d x y := by sorry

alias «GlobalTheory».«Mem».«Col2».«KerRat».«csOf_apply₂» := P2M_GlobalTheory_Mem_Col2_KerRat_csOf_apply__cffac2a63ad6
