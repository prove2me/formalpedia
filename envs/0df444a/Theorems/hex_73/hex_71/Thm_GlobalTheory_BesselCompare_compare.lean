-- Prove2me | Theorems.hex_73.hex_71.Thm_GlobalTheory_BesselCompare_compare
-- name    : GlobalTheory.BesselCompare.compare
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:10:48.375264+00:00
-- url     : https://prove2.me/theorems/73719dce-3e9d-59bd-ae8e-7ffe0b438a09
-- title:
--   Bessel Compare: compare
-- statement:
--   The Bessel Compare construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemberDatumOfFlagTie.lean#L564-L569
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemberDatumOfFlagTie.lean#L564-L569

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

theorem GlobalTheory.BesselCompare.compare {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} (hι : HSpace.IsIsomEmb A B ι) :
    (∀ d : BesselDatum A B ι, ∃ b : BesDat A B ι, (b.y : GA D B) = 1 ∧ (∀ i, b.c i = d.θ) ∧ Same b d) ∧
    (∀ (b : BesDat A B ι) (θ : D.host.E), θ ≠ 0 → ∃ d : BesselDatum A B ι, d.θ = θ ∧ Same b d) ∧
    ∀ (b : BesDat A B ι) (d : BesselDatum A B ι), Same b d → (b.y : GA D B) = 1 → ∀ ψ μ 𝓕 s φ F C a,
      ClauseFlag ψ b μ 𝓕 s φ F C a ↔ ClauseDual ψ d μ 𝓕 s φ F C a := by sorry
