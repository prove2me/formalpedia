-- Prove2me | Theorems.hex_d2.hex_02.Thm_GlobalTheory_Unf_StCheck_exists_quasiFam
-- name    : GlobalTheory.Unf.StCheck.exists_quasiFam
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T20:58:11.883099+00:00
-- url     : https://prove2.me/theorems/d202a301-3989-5901-b03b-3d66c652b36d
-- title:
--   St Check: exists quasi Fam
-- statement:
--   The St Check construction uses the exists quasi Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/LinkSimil.lean#L37-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/LinkSimil.lean#L37-L50

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuous
import Definitions.hex_7d.hex_87.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SymplecticAdjointInclusionZero
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_c7.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LinkSimil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.StCheck
open GlobalTheory.Size (posSp)
open GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule (ofAdj)
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}

theorem GlobalTheory.Unf.StCheck.exists_quasiFam (D : D7) (m : ℕ) (hW : ∀ ψ, IsStdChar D ψ (-1) →
    ∃ χS χL om, IsWeilDatumO ψ (posSp D m) (posSp D 1) χS χL om) :
    ∃ (ψ : AddChar (AF D.host.F) ℂ) (Y : GA D (posSp D m) → WO (posSp D m) (posSp D 1) → ℂ),
      IsStdChar D ψ (-1) ∧ IsQuasiFam ψ _ _ Y ∧ Y 1 ≠ 0 := by sorry
