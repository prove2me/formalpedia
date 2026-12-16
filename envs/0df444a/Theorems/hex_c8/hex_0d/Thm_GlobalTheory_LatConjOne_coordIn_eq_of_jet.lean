-- Prove2me | Theorems.hex_c8.hex_0d.Thm_GlobalTheory_LatConjOne_coordIn_eq_of_jet
-- name    : GlobalTheory.LatConjOne.coordIn_eq_of_jet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:42:42.832068+00:00
-- url     : https://prove2.me/theorems/c80d4f5a-4654-5884-b3b0-84b68b21c6ac
-- title:
--   Lat Conj One: coord In eq of jet
-- statement:
--   The Lat Conj One construction uses the coord In eq of jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordInEqOfJet.lean#L124-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordInEqOfJet.lean#L124-L177

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_71.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordInEqOfJet
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum iterD cWt risingFactor DerivFormula)
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (IsConjWt upIdele IsLatOf)
open GlobalTheory.ToricTransport (coordIn)
open scoped Classical
open GlobalTheory GlobalTheory.LatConjOne

theorem GlobalTheory.LatConjOne.coordIn_eq_of_jet (E : Type) [Field E] [NumberField E] {I : Type} [Fintype I] {d s : ℕ} (hd : 0 < d) (hs : 1 ≤ s)
    (hcard : Fintype.card I = Module.finrank ℚ (maximalRealSubfield E)) (κ : I → ℕ) (ε : ℤˣ) {C x Sv Ω : ℂ} {A : I → ℂ}
    (hΩ : Ω ≠ 0) (hA : ∀ i, A i ≠ 0)
    (h : C ^ (2 * s) * x = 1 * ((cWt E (2 * s) : ℂ) * risingFactor (2 * s) κ * Sv) * ∏ i, (((ε : ℤ) : ℂ) * A i) ^ κ i) :
    coordIn E d s κ Ω Sv = (-((ε : ℤ) : ℂ)) ^ (∑ i, κ i) * x * (C / Ω ^ Fintype.card I) ^ (2 * s) /
      ∏ i, (A i * Ω ^ 2 * (Real.sqrt d : ℝ) / (2 * Real.pi)) ^ κ i := by sorry
