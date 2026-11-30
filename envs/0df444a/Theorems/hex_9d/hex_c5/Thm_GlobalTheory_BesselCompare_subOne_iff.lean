-- Prove2me | Theorems.hex_9d.hex_c5.Thm_GlobalTheory_BesselCompare_subOne_iff
-- name    : GlobalTheory.BesselCompare.subOne_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:26:18.439521+00:00
-- url     : https://prove2.me/theorems/9dc52b22-1981-41b9-b585-b7a3fed2bebd
-- title:
--   Bessel Compare: sub One iff
-- statement:
--   The Bessel Compare construction uses the sub One iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemberDatumOfFlagTie.lean#L100-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemberDatumOfFlagTie.lean#L100-L106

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

theorem GlobalTheory.BesselCompare.subOne_iff (B : HSp D) {ρ : ℕ} (e : Fin ρ → B.V) (n : GA D B) (v : B.V) (a : Fin ρ → AE D) :
    (subOne B n).mulVec (ratV (co B v)) = ((eMat B e).map (incA D)).mulVec a ↔
      actV B n v = vecA B v + ∑ l, a l • vecA B (e l) := by sorry
