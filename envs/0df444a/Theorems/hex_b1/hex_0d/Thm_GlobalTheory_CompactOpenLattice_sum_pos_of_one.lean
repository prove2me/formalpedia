-- Prove2me | Theorems.hex_b1.hex_0d.Thm_GlobalTheory_CompactOpenLattice_sum_pos_of_one
-- name    : GlobalTheory.CompactOpenLattice.sum_pos_of_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:02:17.394722+00:00
-- url     : https://prove2.me/theorems/b10d248d-6ba9-5d69-bae7-e001accef895
-- title:
--   Compact Open Lattice: sum pos of one
-- statement:
--   The Compact Open Lattice construction uses the sum pos of one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntertwinerUniqueScalar.lean#L356-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntertwinerUniqueScalar.lean#L356-L378

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_2c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousOperatorLinear
import Definitions.hex_65.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergInnerPreserving
import Definitions.hex_48.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLinearOperatorL2Isometry
import Definitions.hex_bd.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntertwinerUniqueScalar
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory
open scoped Matrix ENNReal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenLattice
open Filter Topology GlobalTheory.SchurLin ComplexConjugate
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Invertible (2 : K)] {κ : Type} [Fintype κ]

theorem GlobalTheory.CompactOpenLattice.sum_pos_of_one {ψ : AddChar K ℂ} {t : K} (hle : vlat (κ := κ) ψ t ≤ vlat ψ 1)
    (S : Finset ((κ → K) ⧸ vlat (κ := κ) ψ t))
    (hS : ∀ Y, ((vlat (κ := κ) ψ 1 : AddSubgroup (κ → K)) : Set (κ → K)).indicator (1 : (κ → K) → ℂ) Y ≠ 0 →
      (QuotientAddGroup.mk Y : (κ → K) ⧸ vlat (κ := κ) ψ t) ∈ S) :
    0 < ∑ q ∈ S, ‖((vlat (κ := κ) ψ 1 : AddSubgroup (κ → K)) : Set (κ → K)).indicator (1 : (κ → K) → ℂ) q.out‖ ^ 2 := by sorry
