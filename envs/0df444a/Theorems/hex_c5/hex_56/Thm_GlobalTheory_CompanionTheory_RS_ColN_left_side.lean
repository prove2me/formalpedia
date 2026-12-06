-- Prove2me | Theorems.hex_c5.hex_56.Thm_GlobalTheory_CompanionTheory_RS_ColN_left_side
-- name    : GlobalTheory.CompanionTheory.RS.ColN.left_side
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:53:37.781781+00:00
-- url     : https://prove2.me/theorems/c556d86a-ac46-58b8-9b7e-157491ab2746
-- title:
--   Col N: left side
-- statement:
--   The Col N construction uses the left side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableInnerIBlkU.lean#L185-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableInnerIBlkU.lean#L185-L202

import Mathlib
import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableInnerIBlkU
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS GlobalTheory.CompanionTheory.RS.ColN
open PositivityTheory.AdelicQuotientData
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem GlobalTheory.CompanionTheory.RS.ColN.left_side (m d : ℕ) (hm : m = k - (d + 1)) (hd : d + 1 ≤ k) (sf : SFinite (nuD E k d))
    (dt1 : ∀ γ : GL (Fin k) E, Dt (ratGL E k γ) = 1)
    (mod : ∀ g : GA E k, GlobalTheory m g → ∀ F : GA E k → ℝ≥0∞, Measurable F →
      ∫⁻ x : UnipotentBlockColumnIndex k m m → Ad E, F (g * blkU x * g⁻¹) ∂vecMeasure E _ =
        ENNReal.ofReal (Dt g)⁻¹ * ∫⁻ x : UnipotentBlockColumnIndex k m m → Ad E, F (blkU x) ∂vecMeasure E _)
    {F : GA E k → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F h ∂nuB E k m =
      ∑' γ : ({γ | GlobalTheory m γ} : Set (GL (Fin k) E)),
        ∫⁻ y : UnipotentBlockColumnIndex k m m → Ad E, innerI d F (ratGL E k γ.1) (blkU y) ∂vecMeasure E (UnipotentBlockColumnIndex k m m) := by sorry
