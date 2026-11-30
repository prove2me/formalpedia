-- Prove2me | Theorems.hex_cd.hex_9a.Thm_GlobalTheory_BesselCompare_hA_coeff
-- name    : GlobalTheory.BesselCompare.hA_coeff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:20:59.430057+00:00
-- url     : https://prove2.me/theorems/cd9a9041-b444-5523-8ff9-460fbf019223
-- title:
--   Bessel Compare: h A coeff
-- statement:
--   The Bessel Compare construction uses the h A coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemberDatumOfFlagTie.lean#L228-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemberDatumOfFlagTie.lean#L228-L232

import Mathlib
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_10.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_BesselDatum
import Definitions.hex_cc.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BesselPeriodPositionOneEqZero
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
open GlobalTheory GlobalTheory.BesselCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.BesselCompare.hA_coeff (B : HSp D) {ρ : ℕ} (e f : Fin ρ → B.V) (ef : ∀ i j, B.hD (e i) (f j) = if i = j then 1 else 0)
    (a : Fin ρ → AE D) (i : Fin ρ) : hA B (∑ l, a l • vecA B (e l)) (vecA B (f i)) = a i := by sorry
