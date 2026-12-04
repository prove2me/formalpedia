-- Prove2me | Theorems.hex_73.hex_91.Thm_GlobalTheory_FlipMatch_ZMat_exists_integral_renum
-- name    : GlobalTheory.FlipMatch.ZMat.exists_integral_renum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:44:14.630224+00:00
-- url     : https://prove2.me/theorems/73912e22-5e0c-59de-a8fd-9d8aa5f635bc
-- title:
--   ZMat: exists integral renum
-- statement:
--   The ZMat construction uses the exists integral renum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ZetaIdentityPersistsRowColumnChanges.lean#L78-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ZetaIdentityPersistsRowColumnChanges.lean#L78-L88

import Mathlib
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_60.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZetaIdentityPersistsRowColumnChanges
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB mulG colV adjV₁)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At piW psiLoc chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.FlipMatch
noncomputable section
open GlobalTheory GlobalTheory.FlipMatch GlobalTheory.FlipMatch.ZMat
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL Formalism.DoubleCosetMeasures.instBorelGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]

theorem GlobalTheory.FlipMatch.ZMat.exists_integral_renum {A A₁ : Type} [Fintype A] [DecidableEq A] [Fintype A₁] [DecidableEq A₁] (e : A ≃ A₁)
    (μ : Measure (GL A k)) [μ.IsHaarMeasure] (μ₁ : Measure (GL A₁ k)) [μ₁.IsHaarMeasure] :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ f : GL A₁ k → ℂ, ∫ g, f (renum e g) ∂μ = r * ∫ g, f g ∂μ₁ := by sorry
