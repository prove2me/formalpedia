-- Prove2me | Theorems.hex_9c.hex_92.Thm_GlobalTheory_CapHC_qminor_cast
-- name    : GlobalTheory.CapHC.qminor_cast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:21:27.441057+00:00
-- url     : https://prove2.me/theorems/9c92b059-8726-52b6-ae5a-e420ed1e3ec6
-- title:
--   Cap HC: qminor cast
-- statement:
--   The Cap HC construction uses the qminor cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CapelliDetBlockLeviCongrModUpperBlockIdeal.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CapelliDetBlockLeviCongrModUpperBlockIdeal.lean#L71-L73

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
noncomputable section
open GlobalTheory GlobalTheory.CapHC
open Formalism.REAL
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem GlobalTheory.CapHC.qminor_cast {n t t' : ℕ} (X : Fin n → Fin n → A) (h : t' = t) (a b : Fin t → Fin n) (u : ℂ) :
    qminor X (a ∘ finCongr h) (b ∘ finCongr h) u = qminor X a b u := by sorry
