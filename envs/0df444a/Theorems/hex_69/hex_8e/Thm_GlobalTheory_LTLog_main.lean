-- Prove2me | Theorems.hex_69.hex_8e.Thm_GlobalTheory_LTLog_main
-- name    : GlobalTheory.LTLog.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:24:56.806143+00:00
-- url     : https://prove2.me/theorems/698e9658-c6c9-5ea4-a67c-296951833615
-- title:
--   LTLog: main
-- statement:
--   The LTLog construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L267-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L267-L281

import Mathlib
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LTLog
open MvPowerSeries GroundTheory.LocalField.FormalGroup
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
  (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K]
variable (hπ : Irreducible π) {f g : PowerSeries A} (hf : IsLubinTateSeries π f)
  (hg : IsLubinTateSeries π g)
variable [Finite (IsLocalRing.ResidueField A)]

theorem GlobalTheory.LTLog.main :
    PowerSeries.constantCoeff (log K hπ hf) = 0 ∧ PowerSeries.coeff 1 (log K hπ hf) = 1 ∧
    PowerSeries.subst (map (algebraMap A K) (lubinTateFormalGroup hπ hf).toPowerSeries)
        (log K hπ hf) =
      PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) K) (log K hπ hf) +
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) K) (log K hπ hf) ∧
    (∀ a : A, PowerSeries.subst
        (PowerSeries.map (algebraMap A K) (lubinTateHom hπ hf hf a).toPowerSeries) (log K hπ hf) =
      PowerSeries.C (algebraMap A K a) * log K hπ hf) ∧
    PowerSeries.subst (PowerSeries.map (algebraMap A K) f) (log K hπ hf) =
      PowerSeries.C (algebraMap A K π) * log K hπ hf ∧
    ∀ k : ℕ, ∃ b : A, algebraMap A K π ^ Nat.log (Nat.card (IsLocalRing.ResidueField A)) k *
      PowerSeries.coeff k (log K hπ hf) = algebraMap A K b := by sorry
