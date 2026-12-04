-- Prove2me | Theorems.hex_97.hex_fa.Thm_GlobalTheory_CobHom_coeff_cob1_additive_law_binomial
-- name    : GlobalTheory.CobHom.coeff_cob1_additive_law_binomial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:29:24.435059+00:00
-- url     : https://prove2.me/theorems/97fae7dc-aa95-5cb9-af41-c59154a5e4ea
-- title:
--   Cob Hom: coeff cob1 additive law binomial
-- statement:
--   The Cob Hom construction uses the coeff cob1 additive law binomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffCob1HomogLiftBinomial.lean#L208-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffCob1HomogLiftBinomial.lean#L208-L237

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

theorem GlobalTheory.CobHom.coeff_cob1_additive_law_binomial (d : ℕ) (f : MvPowerSeries (Fin d) R) (a e : Fin d →₀ ℕ) :
    coeff (Finsupp.sumElim a e) (cob1 (addLaw R d) f) =
      ((∏ s, ((a + e) s).choose (a s) : ℕ) : R) * coeff (a + e) f -
        (if e = 0 then coeff a f else 0) - (if a = 0 then coeff e f else 0) := by sorry
