-- Prove2me | Theorems.hex_a1.hex_d8.Thm_GlobalTheory_SUCovolConj_isFundamentalDomain_conj
-- name    : GlobalTheory.SUCovolConj.isFundamentalDomain_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:24:00.56843+00:00
-- url     : https://prove2.me/theorems/a1d82590-db21-5d2c-a160-283d275b0262
-- title:
--   SUCovol Conj: is Fundamental Domain conj
-- statement:
--   The SUCovol Conj construction uses the is Fundamental Domain conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianGramDiagonalSignatureUnitary.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianGramDiagonalSignatureUnitary.lean#L16-L31

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_32.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianGramDiagonalSignatureUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SUCovolConj
open MeasureTheory Set
open scoped Pointwise
variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X]

theorem GlobalTheory.SUCovolConj.isFundamentalDomain_conj (μ : Measure X) [μ.IsMulLeftInvariant] [SFinite μ]
    (H H' : Subgroup X) (s : X) (hH : ∀ g, g ∈ H' ↔ s⁻¹ * g * s ∈ H) {D : Set X}
    (hD : IsFundamentalDomain H D μ) :
    IsFundamentalDomain H' ((MulAut.conj s).toEquiv '' D) μ := by sorry
