-- Prove2me | Theorems.hex_d5.hex_3c.Thm_GlobalTheory_UnitTransl_haar_val_add_invariant
-- name    : GlobalTheory.UnitTransl.haar_val_add_invariant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T22:08:47.993388+00:00
-- url     : https://prove2.me/theorems/d53c24c3-b065-55bf-a464-8ef4ea715130
-- title:
--   Unit Transl: haar val add invariant
-- statement:
--   The Unit Transl construction uses the haar val add invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HaarAdelicUpperUnitriangularEntryTranslateInvari.lean#L310-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HaarAdelicUpperUnitriangularEntryTranslateInvari.lean#L310-L359

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_5c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HaarAdelicUpperUnitriangularEntryTranslateInvari
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ComplexOrder ENNReal NNReal ContDiff
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.UnitTransl
variable {D : D7} {ρ : ℕ}
attribute [local instance] t2AE tagMx lcMx scMx t2Mx borelMx borelUX
attribute [local instance] lcSup
attribute [local instance] ccs

theorem GlobalTheory.UnitTransl.haar_val_add_invariant : ∀ (D : D7) (ρ : ℕ) (ν : Measure (UX D ρ)), ν.IsHaarMeasure →
    Measurable (fun u : UX D ρ => (u.1.1 : Mx D ρ ρ)) ∧
    IsFiniteMeasureOnCompacts (Measure.map (fun u : UX D ρ => (u.1.1 : Mx D ρ ρ)) ν) ∧
    ∀ t : Mx D ρ ρ, (∀ i j, ¬ i < j → t i j = 0) →
      Measure.map (fun x => x + t) (Measure.map (fun u : UX D ρ => (u.1.1 : Mx D ρ ρ)) ν) =
        Measure.map (fun u : UX D ρ => (u.1.1 : Mx D ρ ρ)) ν := by sorry
