-- Prove2me | Theorems.hex_84.hex_1b.Thm_GlobalTheory_CompanionTheory_RS_ColN_right_inner
-- name    : GlobalTheory.CompanionTheory.RS.ColN.right_inner
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:16:25.511+00:00
-- url     : https://prove2.me/theorems/841b8160-c0eb-5971-8a08-96acf3f6574a
-- title:
--   Col N: right inner
-- statement:
--   The Col N construction uses the right inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableInnerIBlkU.lean#L204-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableInnerIBlkU.lean#L204-L214

import Mathlib
import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableInnerIBlkU
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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

theorem GlobalTheory.CompanionTheory.RS.ColN.right_inner (m d : ℕ) (hm : m = k - (d + 1)) (hd : d + 1 ≤ k) {F : GA E k → ℝ≥0∞} (hF : Measurable F)
    (x : UnipotentBlockColumnIndex k m m → Ad E) :
    ∫⁻ h, F ((blkU x)⁻¹ * h) ∂nuP E k m =
      ∑' γ : ({γ | GlobalTheory m γ} : Set (GL (Fin k) E)), ∑' c : UnipotentBlockColumnIndex k m m → E,
        innerI d F (ratGL E k γ.1) (blkU (-x + fun t => algebraMap E (Ad E) (c t))) := by sorry
