-- Prove2me | Theorems.hex_9e.hex_82.Thm_P2M_GlobalTheory_SkewLat_DualPairConj_fwd__0a535503ebd9
-- name    : P2M_GlobalTheory_SkewLat_DualPairConj_fwd__0a535503ebd9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:57:26.941745+00:00
-- url     : https://prove2.me/theorems/9e82d7ae-2426-52fd-afe3-cf7555ce2b5c
-- title:
--   P2 M Global Theory Skew Lat Dual Pair Conj fwd  0a535503ebd9: P2 M Global Theory Skew Lat Dual Pair Conj fwd  0a535503ebd9
-- statement:
--   The P2 M Global Theory Skew Lat Dual Pair Conj fwd  0a535503ebd9 construction uses the P2 M Global Theory Skew Lat Dual Pair Conj fwd  0a535503ebd9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledLatticeConjDirectSumTraceSelfDual.lean#L40-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledLatticeConjDirectSumTraceSelfDual.lean#L40-L71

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

theorem P2M_GlobalTheory_SkewLat_DualPairConj_fwd__0a535503ebd9 (hs : ∀ c ∈ D.host.AA, star c ∈ D.host.AAbar) (S : HSp D)
    {Λ : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
    (hΛ : IsSelfDualC S Λ) {x y : Fin S.rank → D.host.E} (hx : x ∈ conjSub (scLat D.host.AA (conjSub Λ)))
    (hy : y ∈ conjSub (scLat D.host.AA (conjSub Λ))) :
    IntTr (D.host.xi0 * hS S x y) := by sorry

alias «GlobalTheory».«SkewLat».«DualPairConj».«fwd'» := P2M_GlobalTheory_SkewLat_DualPairConj_fwd__0a535503ebd9
