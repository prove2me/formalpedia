-- Prove2me | Theorems.hex_9f.hex_0a.Thm_GlobalTheory_OrderNorm_log_adicAbv
-- name    : GlobalTheory.OrderNorm.log_adicAbv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:07:18.106852+00:00
-- url     : https://prove2.me/theorems/9f0a1656-54af-538a-bc79-e562f2e794f9
-- title:
--   Order Norm: log adic Abv
-- statement:
--   The Order Norm construction uses the log adic Abv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumLengthMulLogCardEqNegLogAdicAbvNorm.lean#L54-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumLengthMulLogCardEqNegLogAdicAbvNorm.lean#L54-L112

import Mathlib
import Definitions.hex_4b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsDiscreteValuationRingLocalizationOfIsDedekindD
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OrdFracEqValuationInvOfIsLocalization
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumLengthMulLogCardEqNegLogAdicAbvNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing IsDiscreteValuationRing
open GlobalTheory
open GlobalTheory.OrderNorm

theorem GlobalTheory.OrderNorm.log_adicAbv (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra (𝓞 F) A]
    [IsLocalization.AtPrime A v.asIdeal] [Algebra A F] [IsScalarTower (𝓞 F) A F]
    [IsFractionRing A F] {a : A} (ha : a ≠ 0) :
    ((addVal A a).toNat : ℝ) * Real.log (Nat.card (ResidueField A)) =
      -Real.log (NumberField.HeightOneSpectrum.adicAbv F v (algebraMap A F a)) := by sorry
