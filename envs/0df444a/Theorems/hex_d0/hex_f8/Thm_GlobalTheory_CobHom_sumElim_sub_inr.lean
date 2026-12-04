-- Prove2me | Theorems.hex_d0.hex_f8.Thm_GlobalTheory_CobHom_sumElim_sub_inr
-- name    : GlobalTheory.CobHom.sumElim_sub_inr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:07:02.390795+00:00
-- url     : https://prove2.me/theorems/d0f897b9-6597-5793-9907-0d8efe0ed037
-- title:
--   Cob Hom: sum Elim sub inr
-- statement:
--   The Cob Hom construction uses the sum Elim sub inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffCob1HomogLiftBinomial.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffCob1HomogLiftBinomial.lean#L35-L41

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

theorem GlobalTheory.CobHom.sumElim_sub_inr {d : ℕ} (a e : Fin d →₀ ℕ) (j : Fin d) :
    Finsupp.sumElim a e - Finsupp.single (Sum.inr j) 1 =
      Finsupp.sumElim a (e - Finsupp.single j 1) := by sorry
