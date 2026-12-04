-- Prove2me | Theorems.hex_ce.hex_c7.Thm_GlobalTheory_LiftTypePrime_isHomogeneous_of_mem_weyl
-- name    : GlobalTheory.LiftTypePrime.isHomogeneous_of_mem_weyl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:34:35.982255+00:00
-- url     : https://prove2.me/theorems/cec74799-412c-5cbb-bce0-d3db0a43c399
-- title:
--   Lift Type Prime: is Homogeneous of mem weyl
-- statement:
--   The Lift Type Prime construction uses the is Homogeneous of mem weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsHomogeneousOfMemWeyl.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsHomogeneousOfMemWeyl.lean#L36-L44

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

theorem GlobalTheory.LiftTypePrime.isHomogeneous_of_mem_weyl {ν : Fin a → ℕ} (hν : Antitone ν) {f : MvPolynomial (Fin a × Fin a) ℤ}
    (hf : f ∈ weyl ℤ a a le_rfl ν) : f.IsHomogeneous (∑ r, ν r) := by sorry
