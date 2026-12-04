-- Prove2me | Theorems.hex_d2.hex_d0.Thm_GlobalTheory_Hk3_LatModel_exists_locPair
-- name    : GlobalTheory.Hk3.LatModel.exists_locPair
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:04:08.906652+00:00
-- url     : https://prove2.me/theorems/d2d0d455-23cd-5364-9838-68d7d5e342bb
-- title:
--   Lat Model: exists loc Pair
-- statement:
--   The Lat Model construction uses the exists loc Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryGl1UnitValuation.lean#L226-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryGl1UnitValuation.lean#L226-L323

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_18.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryGl1UnitValuation
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.LatModel
open Classical
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.LatModel.exists_locPair [CharZero L] {ϖ : L} {σ : L →+* L} {q : ℕ} (h : Formalism.UG.IsUnramInv ϖ σ q) (hq : Odd q) :
    ∃ (δ : L) (ψ : AddChar L ℂ) (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M)
      (ρ : Matrix (Fin 1) (Fin 1) L → Module.End ℂ M)
      (ω : Formalism.UG.UJ σ ((1 : GL (Fin 1) L) : Matrix (Fin 1) (Fin 1) L) × Formalism.UG.UJ σ ((1 : GL (Fin 1) L) : Matrix (Fin 1) (Fin 1) L) →* Module.End ℂ M) (s : M),
      LocPair ϖ σ q δ 1 1 ψ ρ ω ∧ s ≠ 0 ∧ LocVac ρ s ∧ Submodule.span ℂ (Set.range fun x => ρ x s) = ⊤ ∧
        ∃ x, ρ x s ∉ Submodule.span ℂ {s} := by sorry
