-- Prove2me | Theorems.hex_87.hex_08.Thm_GlobalTheory_BesselCompare_exists_dual
-- name    : GlobalTheory.BesselCompare.exists_dual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:20:59.812146+00:00
-- url     : https://prove2.me/theorems/8708be05-4522-56f1-8b65-4c168b34451f
-- title:
--   Bessel Compare: exists dual
-- statement:
--   The Bessel Compare construction uses the exists dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemberDatumOfFlagTie.lean#L396-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemberDatumOfFlagTie.lean#L396-L428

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
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}

theorem GlobalTheory.BesselCompare.exists_dual (hι : HSpace.IsIsomEmb A B ι) {ρ : ℕ} (e : Fin ρ → B.V) (z : B.V)
    (hli : LinearIndependent D.host.E e) (ee : ∀ i j, B.hT (e i) (e j) = 0) (eA : ∀ i x, B.hT (ι x) (e i) = 0)
    (ez : ∀ i, B.hT z (e i) = 0) (zA : ∀ x, B.hT z (ι x) = 0) (zz : B.hT z z ≠ 0) :
    ∃ f : Fin ρ → B.V, (∀ i j, B.hT (f i) (f j) = 0) ∧ (∀ i j, B.hT (f j) (e i) = if i = j then 1 else 0) ∧
      (∀ i x, B.hT (f i) (ι x) = 0) ∧ ∀ i, B.hT (f i) z = 0 := by sorry
