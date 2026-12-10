-- Prove2me | Theorems.hex_5f.hex_69.Thm_GlobalTheory_LocSW_Lin_siegelRule_linOm
-- name    : GlobalTheory.LocSW.Lin.siegelRule_linOm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T21:10:25.015689+00:00
-- url     : https://prove2.me/theorems/5f698ac1-460b-50c8-a618-81a6ae074622
-- title:
--   Lin: siegel Rule lin Om
-- statement:
--   The Lin construction uses the siegel Rule lin Om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocallyConstantLinOm.lean#L227-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocallyConstantLinOm.lean#L227-L302

import Mathlib
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemKFinOfIsLocallyConstant
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantLinOm
import Definitions.hex_96.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantLinOm
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_df.hex_b4.Thm_GlobalTheory_HypPair_siegelRule_linOm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM MeasureTheory Matrix ValuativeRel Filter
open scoped Topology
open GlobalTheory GlobalTheory.LocSW GlobalTheory.LocSW.Lin
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {A : Type} [CommRing A] [Algebra k A] {c : A →ₐ[k] A} {δ : A} {β ν κ : Type} [Fintype β]
  [DecidableEq β] [Fintype ν] [DecidableEq ν] [Fintype κ] {JB : Matrix β β A} {ψ : AddChar k ℂ}
variable [Invertible (2 : k)]

theorem GlobalTheory.LocSW.Lin.siegelRule_linOm (hq : IsQuad c δ) (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) (e : (β → A) ≃ₗ[k] (κ → k))
    (co : Darboux (WeilM.symp c (-1) (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) A) JB) κ)
    (hco : ∀ x, (co.e x).1 = e (x 0) ∧ ∀ u, e u ⬝ᵥ (co.e x).2 = trB c JB u (x 1)) {C : Matrix β ν A} (hL : IsLagr c JB C) :
    SiegelRule c (sbClass k) ψ (-1) _ _ co 1 C (linOm c JB e) ∧ ∃ l : ((κ → k) → ℂ) →ₗ[ℂ] ℂ,
      (∀ z : Matrix (Fin 2) ν A, ∀ φ ∈ SB (κ → k), l (co.rho ψ (z * Cᵀ) φ) = l φ) ∧ ∃ φ ∈ SB (κ → k), l φ ≠ 0 := by sorry
