-- Prove2me | Theorems.hex_73.hex_d2.Thm_GlobalTheory_LiftTypePrime_natW_anti
-- name    : GlobalTheory.LiftTypePrime.natW_anti
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:22:49.795385+00:00
-- url     : https://prove2.me/theorems/73d21711-e70b-5fbe-9656-9b1c5c3557ed
-- title:
--   Lift Type Prime: nat W anti
-- statement:
--   The Lift Type Prime construction uses the nat W anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsHomogeneousOfMemWeyl.lean#L137-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsHomogeneousOfMemWeyl.lean#L137-L138

import Mathlib
import Definitions.hex_f0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelJets
import Definitions.hex_bd.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RenameUpperLeftCornerMemWeylLatticeStatement
import Definitions.hex_54.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylRowActionMemWeylLatticeSquareStatement
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
import Definitions.hex_ca.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHomogeneousOfMemWeyl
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
variable {D : D7} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup}

theorem GlobalTheory.LiftTypePrime.natW_anti {n : ℕ} (l : DomWeight n) : Antitone l.natW := by sorry
