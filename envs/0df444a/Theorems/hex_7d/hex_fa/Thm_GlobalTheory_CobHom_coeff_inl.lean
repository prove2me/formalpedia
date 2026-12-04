-- Prove2me | Theorems.hex_7d.hex_fa.Thm_GlobalTheory_CobHom_coeff_inl
-- name    : GlobalTheory.CobHom.coeff_inl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:29:51.523202+00:00
-- url     : https://prove2.me/theorems/7dfa0912-8888-5392-9d8c-8b2ae485f031
-- title:
--   Cob Hom: coeff inl
-- statement:
--   The Cob Hom construction uses the coeff inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffCob1HomogLiftBinomial.lean#L239-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffCob1HomogLiftBinomial.lean#L239-L246

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_0a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawLinearCoeffAdditive
import Definitions.hex_f1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryEqAdditiveLeadingTerms
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneous
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffCob1HomogLiftBinomial
import Theorems.hex_60.hex_7d.Thm_GlobalTheory_Katz_LowLaw_coeff_inl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
noncomputable section
open GlobalTheory GlobalTheory.CobHom
open GlobalTheory.HomogCob
variable {R : Type} [CommRing R]

theorem GlobalTheory.CobHom.coeff_inl {B O : Type} [CommRing B] [CommRing O] {θ : B →+* O} {d : ℕ}
    {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B} (h : IsLift θ μ) (i j : Fin d) :
    coeff (Finsupp.single (Sum.inl j) 1) (μ i) = if j = i then 1 else 0 := by sorry
