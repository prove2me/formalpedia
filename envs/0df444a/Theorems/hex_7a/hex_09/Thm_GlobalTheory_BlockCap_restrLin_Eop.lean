-- Prove2me | Theorems.hex_7a.hex_09.Thm_GlobalTheory_BlockCap_restrLin_Eop
-- name    : GlobalTheory.BlockCap.restrLin_Eop
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:04:09.120156+00:00
-- url     : https://prove2.me/theorems/7a09bb9c-d3d3-5b22-b3fb-4b8dc0b972b7
-- title:
--   Block Cap: restr Lin Eop
-- statement:
--   The Block Cap construction uses the restr Lin Eop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CapelliDetDiagonalBlockActsByInfinitesimalCharac.lean#L253-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CapelliDetDiagonalBlockActsByInfinitesimalCharac.lean#L253-L262

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_1a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetDiagonalBlockActsByInfinitesimalCharac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open scoped ContDiff Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
noncomputable section
open GlobalTheory GlobalTheory.BlockCap
open Matrix
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {c N : ℕ} {n : Fin c → ℕ}

theorem GlobalTheory.BlockCap.restrLin_Eop (e : (Σ j, Fin (n j)) ≃ Fin N) (m : Levi (Ad E) fun j => Fin (n j)) (i : Fin c)
    (τ : E →+* ℂ) (p q : Fin (n i)) :
    restrLin e m i ∘ₗ Eop (a := N) τ (e ⟨i, p⟩) (e ⟨i, q⟩) = Eop τ p q ∘ₗ restrLin e m i := by sorry
