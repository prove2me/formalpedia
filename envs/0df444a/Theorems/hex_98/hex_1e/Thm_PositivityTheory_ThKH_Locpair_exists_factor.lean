-- Prove2me | Theorems.hex_98.hex_1e.Thm_PositivityTheory_ThKH_Locpair_exists_factor
-- name    : PositivityTheory.ThKH.Locpair.exists_factor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:31:51.870411+00:00
-- url     : https://prove2.me/theorems/981edbbe-8afc-56da-ae6f-2e83c58e3258
-- title:
--   Locpair: exists factor
-- statement:
--   The Locpair construction uses the exists factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/LocpairUnit.lean#L13-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/LocpairUnit.lean#L13-L67

import Definitions.hex_5b.hex_79.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairAlg
import Definitions.hex_77.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_WeilRepresentationSplittingsDiffer
import Definitions.hex_2b.hex_7f.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairUnit
import Theorems.hex_85.hex_42.Thm_GlobalTheory_DivisibleHom_exists_factor
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_EmbChart_compFin_tensAt
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_ed.hex_2d.Thm_GlobalTheory_EmbChart_tensAt_mul_right
import Theorems.hex_fe.hex_ce.Thm_GlobalTheory_EmbChart_tensAt_tmul
import Theorems.hex_a8.hex_cb.Thm_GlobalTheory_EndDivisible_exists_factor
import Theorems.hex_30.hex_99.Thm_GlobalTheory_Mem_SignatureFactor_exists_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locpair
open scoped Matrix TensorProduct ENNReal NNReal
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK PositivityTheory.ThKH.Locrep
open MeasureTheory
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right tensAt tensAt_tmul compFin_tensAt tensAt_mul_right)

theorem PositivityTheory.ThKH.Locpair.exists_factor {A K : Type} [AddCommGroup A] [AddCommGroup K] {ev : A →+ K} {ι : K →+ A} [TopologicalSpace A]
    [IsTopologicalAddGroup A] [T2Space A] [TopologicalSpace K] [IsTopologicalAddGroup K] [LocallyCompactSpace K]
    [SecondCountableTopology K] [MeasurableSpace A] [BorelSpace A] [MeasurableSpace K] [BorelSpace K]
    (h : ∀ y, ev (ι y) = y) (hev : Continuous ev) (hι : Continuous ι) (μ : Measure A) [μ.IsAddHaarMeasure] (μ' : Measure K)
    [μ'.IsAddHaarMeasure] {Φ : A → ℂ} (h1 : Continuous Φ) (h2 : HasCompactSupport Φ) (h3 : Φ 0 ≠ 0) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ φ : K → ℂ, Continuous φ → ∫⁻ x, ‖Pm ev ι φ 0 Φ x‖ₑ ^ 2 ∂μ = c * ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂μ' := by sorry
