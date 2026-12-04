-- Prove2me | Theorems.hex_b5.hex_6e.Thm_GlobalTheory_Ker_HypModel_hypotheses
-- name    : GlobalTheory.Ker.HypModel.hypotheses
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:15:16.358404+00:00
-- url     : https://prove2.me/theorems/b56e5dae-e19d-5d18-884c-5266dd215f66
-- title:
--   Hyp Model: hypotheses
-- statement:
--   The Hyp Model construction uses the hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/HaarFundamentalDomain/ExistsHaarFundDom.lean#L29-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/HaarFundamentalDomain/ExistsHaarFundDom.lean#L29-L47

import Mathlib
import Definitions.hex_bf.hex_b5.Def_Development_AbelianVarietyTheory_Statements_HaarFundamentalDomain_KernelSt
import Definitions.hex_09.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCtxBase
import Definitions.hex_94.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionFundamentalDomainInnerProductBasic
import Definitions.hex_5d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsWeakOneOfRankZero
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_dc.hex_91.Def_Development_AbelianVarietyTheory_Statements_HaarFundamentalDomain_ExistsHaarFundDom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.HypModel

theorem GlobalTheory.Ker.HypModel.hypotheses (D : D7) (p q : ℕ) : ∃ (S T : HSp D) (C : Ctx S T), T.rank = p + q ∧ C.X.p0 = p ∧
    4 * (Module.finrank ℚ D.host.E * T.rank) + 4 ≤ S.rank ∧ T.rank ≤ S.rank ∧
    (∃ μ 𝓕, IsCovolOne (ratL T S) μ 𝓕) ∧
    (∃ (Lv : SW.Level C.X) (M : ℕ) (B : C.Bas) (f' : WO S T → ℂ), IdemTwo Lv.w ∧ 0 < M ∧
      (M : 𝓞 D.host.E) ∈ Lv.𝔪 ∧ C.IsB B ∧ C.IsBase Lv B f') ∧
    C.IsFam (fun _ : Fin 1 => 1) ∧
    (∃ (ν : Measure (GA D S)) (𝓖 : Set (GA D S)), ν.IsHaarMeasure ∧ IsFundamentalDomain (GQ S) 𝓖 ν) ∧
    (∃ ν : Measure (GA D T), ν.IsHaarMeasure) ∧
    (p + q = 0 → ∃ om, IsWeak C.ψ S T om) := by sorry
