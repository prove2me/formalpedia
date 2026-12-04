-- Prove2me | Theorems.hex_ad.hex_86.Thm_GlobalTheory_TraceClassRank_isLatIn_comap
-- name    : GlobalTheory.TraceClassRank.isLatIn_comap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:15:51.233259+00:00
-- url     : https://prove2.me/theorems/ad861965-c3b2-53f4-8425-419a77a33371
-- title:
--   Trace Class Rank: is Lat In comap
-- statement:
--   The Trace Class Rank construction uses the is Lat In comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelSpanOverClasses.lean#L49-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelSpanOverClasses.lean#L49-L66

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
variable {K : Type} [Field K] [NumberField K] {n n' : ℕ}

theorem GlobalTheory.TraceClassRank.isLatIn_comap (w : (Fin n → K) ≃ₗ[K] (Fin n' → K)) {e : (Fin n → K) →ₗ[K] (Fin n → K)}
    {e' : (Fin n' → K) →ₗ[K] (Fin n' → K)} (he : ∀ x, w (e x) = e' (w x)) {V : Submodule K (Fin n' → K)}
    {B : Submodule (𝓞 K) (Fin n' → K)} (h : Formalism.EigenvalueLevelCeiling.IsLatIn V (B.map (e'.restrictScalars (𝓞 K)))) :
    Formalism.EigenvalueLevelCeiling.IsLatIn (V.comap w.toLinearMap)
      ((B.comap (w.toLinearMap.restrictScalars (𝓞 K))).map (e.restrictScalars (𝓞 K))) := by sorry
