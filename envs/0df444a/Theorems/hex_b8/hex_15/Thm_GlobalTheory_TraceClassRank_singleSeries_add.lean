-- Prove2me | Theorems.hex_b8.hex_15.Thm_GlobalTheory_TraceClassRank_singleSeries_add
-- name    : GlobalTheory.TraceClassRank.singleSeries_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:47:47.70299+00:00
-- url     : https://prove2.me/theorems/b8157cd2-6b08-5839-aba8-c3f88541f310
-- title:
--   Trace Class Rank: single Series add
-- statement:
--   The Trace Class Rank construction uses the single Series add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelSpanOverClasses.lean#L194-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelSpanOverClasses.lean#L194-L198

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_47.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueInjectivityAt
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Definitions.hex_37.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NablaDeltaOperatorLatticePreserved
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeExtensionAlongFieldEmbeddingDuals
import Definitions.hex_e2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualFrLatticeHolds
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_98.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelSpanOverClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TraceClassRank
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies GlobalTheory.OnTies
open Formalism.HermitianLatticesTheory (localization₂)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m)
variable {R i}

theorem GlobalTheory.TraceClassRank.singleSeries_add (ω : WeilRep D i) (φ : Datum.WO (Vc D i) (Wc D i) → ℂ) (h : GA D (Vc D i)) (w w' : (R.cV i).W)
    (v : ∀ ρ, lowT (R.MW i (sg0 D A)) ρ) :
    singleSeries R i ω φ h (w + w') v = singleSeries R i ω φ h w v + singleSeries R i ω φ h w' v := by sorry
