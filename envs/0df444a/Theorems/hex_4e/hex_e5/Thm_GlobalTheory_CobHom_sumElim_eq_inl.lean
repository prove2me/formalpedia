-- Prove2me | Theorems.hex_4e.hex_e5.Thm_GlobalTheory_CobHom_sumElim_eq_inl
-- name    : GlobalTheory.CobHom.sumElim_eq_inl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:06:59.737891+00:00
-- url     : https://prove2.me/theorems/4ee503dc-814e-5ace-b640-02bdc28ff19e
-- title:
--   Cob Hom: sum Elim eq inl
-- statement:
--   The Cob Hom construction uses the sum Elim eq inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffCob1HomogLiftBinomial.lean#L186-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffCob1HomogLiftBinomial.lean#L186-L194

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_0a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawLinearCoeffAdditive
import Definitions.hex_f1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryEqAdditiveLeadingTerms
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneous
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffCob1HomogLiftBinomial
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

theorem GlobalTheory.CobHom.sumElim_eq_inl {d : ℕ} (a e δ : Fin d →₀ ℕ) :
    Finsupp.sumElim a e = δ.mapDomain Sum.inl ↔ e = 0 ∧ δ = a := by sorry
