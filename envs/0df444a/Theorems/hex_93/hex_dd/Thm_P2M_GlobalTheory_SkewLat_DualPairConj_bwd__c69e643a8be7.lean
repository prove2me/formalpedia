-- Prove2me | Theorems.hex_93.hex_dd.Thm_P2M_GlobalTheory_SkewLat_DualPairConj_bwd__c69e643a8be7
-- name    : P2M_GlobalTheory_SkewLat_DualPairConj_bwd__c69e643a8be7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:57:21.511479+00:00
-- url     : https://prove2.me/theorems/93dd1e7d-9295-508f-abcf-7f856724c950
-- title:
--   P2 M Global Theory Skew Lat Dual Pair Conj bwd  c69e643a8be7: P2 M Global Theory Skew Lat Dual Pair Conj bwd  c69e643a8be7
-- statement:
--   The P2 M Global Theory Skew Lat Dual Pair Conj bwd  c69e643a8be7 construction uses the P2 M Global Theory Skew Lat Dual Pair Conj bwd  c69e643a8be7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledLatticeConjDirectSumTraceSelfDual.lean#L73-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledLatticeConjDirectSumTraceSelfDual.lean#L73-L106

import Mathlib
import Definitions.hex_f8.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianLatticeLocalBases
import Definitions.hex_bb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBlockSumSelfDualTraceSkewForm
import Definitions.hex_d3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemPolarizationIdealOfMemConj
import Definitions.hex_f6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledLatticeConjDirectSumTraceSelfDual
import Theorems.hex_92.hex_21.Thm_GlobalTheory_TripleSpaceW_coe_conjO
import Theorems.hex_c0.hex_dc.Thm_GlobalTheory_TripleSpaceW_mem_conjSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (skewGram)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped nonZeroDivisors
open GlobalTheory.TripleSpaceW (conjSub mem_conjSub conjO coe_conjO)
open GlobalTheory.SkewLat (scLat pairLat)
open GlobalTheory.SkewLat.DualPair
noncomputable section
open GlobalTheory GlobalTheory.SkewLat GlobalTheory.SkewLat.DualPairConj
variable {D : D7}

theorem P2M_GlobalTheory_SkewLat_DualPairConj_bwd__c69e643a8be7 (hc : ∀ c ∈ D.host.AAbar, star c ∈ D.host.AA) (S : HSp D)
    {Λ : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} (hΛ : IsSelfDualC S Λ) {y : Fin S.rank → D.host.E}
    (h : ∀ a ∈ D.host.AA, ∀ s ∈ Λ, IntTr (D.host.xi0 * hS S (star a • s) y)) :
    y ∈ conjSub (scLat D.host.AA (conjSub Λ)) := by sorry

alias «GlobalTheory».«SkewLat».«DualPairConj».«bwd'» := P2M_GlobalTheory_SkewLat_DualPairConj_bwd__c69e643a8be7
