-- Prove2me | Theorems.hex_b6.hex_f2.Thm_GlobalTheory_LiftTypePrime_coeff_subGen_mem
-- name    : GlobalTheory.LiftTypePrime.coeff_subGen_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:34:27.202636+00:00
-- url     : https://prove2.me/theorems/b6f26be6-b6a2-5c9a-97cc-93a645d6fb82
-- title:
--   Lift Type Prime: coeff sub Gen mem
-- statement:
--   The Lift Type Prime construction uses the coeff sub Gen mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsHomogeneousOfMemWeyl.lean#L54-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsHomogeneousOfMemWeyl.lean#L54-L105

import Mathlib
import Definitions.hex_f0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelJets
import Definitions.hex_bd.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RenameUpperLeftCornerMemWeylLatticeStatement
import Definitions.hex_54.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylRowActionMemWeylLatticeSquareStatement
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
import Definitions.hex_ca.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHomogeneousOfMemWeyl
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LiftTypePrime
open NumberField MvPolynomial Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta GlobalTheory.IndefiniteRowSideFullHecke.IntegralityWeylConditions
open Formalism.GradedWeylDivisibility
variable {a b : ℕ} (hab : a ≤ b)

theorem GlobalTheory.LiftTypePrime.coeff_subGen_mem {ν : Fin a → ℕ} {ν' : Fin b → ℕ} (hν : Antitone ν')
    (h : ∀ j : Fin b, ν' j = if h : (j : ℕ) < a then ν ⟨j, h⟩ else 0) {f : MvPolynomial (Fin a × Fin a) ℤ}
    (hf : f ∈ weyl ℤ a a le_rfl ν) (α : Fin b × Fin a →₀ ℕ) : (subGen hab f).coeff α ∈ weyl ℤ b b le_rfl ν' := by sorry
