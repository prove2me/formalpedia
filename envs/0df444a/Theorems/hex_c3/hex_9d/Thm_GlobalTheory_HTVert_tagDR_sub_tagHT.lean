-- Prove2me | Theorems.hex_c3.hex_9d.Thm_GlobalTheory_HTVert_tagDR_sub_tagHT
-- name    : GlobalTheory.HTVert.tagDR_sub_tagHT
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T06:56:01.617744+00:00
-- url     : https://prove2.me/theorems/c39dbd61-6a5e-5cd6-8199-c84d1efcffdc
-- title:
--   HTVert: tag DR sub tag HT
-- statement:
--   The HTVert construction uses the tag DR sub tag HT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamHodgeTateDifferenceKilled.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamHodgeTateDifferenceKilled.lean#L24-L29

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_00.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeParameterMaxTwoStatement
import Definitions.hex_14.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeKillsDifferenceStatement
import Definitions.hex_83.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHodgeTateDifferenceKilled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.HTVert
open MvPolynomial Formalism.BasicNotions.DV

theorem GlobalTheory.HTVert.tagDR_sub_tagHT (Tau : Type) [Fintype Tau] (N : ℕ) (Q : MvPolynomial (Rt Tau N) ℝ) :
    ∃ c : Rt Tau N → MvPolynomial (Vm Tau N) ℝ,
      tagDR Tau N Q - tagHT Tau N Q = ∑ y, (X (Sum.inl (false, y)) - X (Sum.inl (true, y))) * c y := by sorry
