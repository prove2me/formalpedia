-- Prove2me | Theorems.hex_cc.hex_38.Thm_PositivityTheory_AdelicQuotientData_HermitianFormNormLemmas_props_succ
-- name    : PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.props_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:58.365052+00:00
-- url     : https://prove2.me/theorems/cc38286d-4e69-5c49-93e2-d06a6097459c
-- title:
--   Hermitian Form Norm Lemmas: props succ
-- statement:
--   The Hermitian Form Norm Lemmas construction uses the props succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentBlockMeasure.lean#L284-L420
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentBlockMeasure.lean#L284-L420

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_c2.hex_80.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentBlockMeasure
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
attribute [local instance] sc_GA
attribute [local instance] borel_GA
attribute [local instance] sf_adele
attribute [local instance] neg_adele
attribute [local instance] PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.vec_sf PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.vec_add PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.vec_neg
attribute [local instance] sf_nuD

theorem PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.props_succ (hDt : ∀ j (u : GA E k), UU j u → Dt u = 1)
    (hMod : ∀ j < k, ∀ g : GA E k, GlobalTheory j g → ∀ F : GA E k → ℝ≥0∞, Measurable F →
      ∫⁻ x : UnipotentBlockColumnIndex k j j → Ad E, F (g * blkU x * g⁻¹) ∂vecMeasure E _ =
        ENNReal.ofReal (Dt g)⁻¹ * ∫⁻ x : UnipotentBlockColumnIndex k j j → Ad E, F (blkU x) ∂vecMeasure E _)
    (d : ℕ) (hd : d + 1 ≤ k) (ih : Props (E := E) (k := k) d) : Props (E := E) (k := k) (d + 1) := by sorry
