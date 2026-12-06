-- Prove2me | Theorems.hex_ad.hex_0b.Thm_GlobalTheory_SplitUniq_le_one_iff_frac
-- name    : GlobalTheory.SplitUniq.le_one_iff_frac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:16:37.844602+00:00
-- url     : https://prove2.me/theorems/ad0b337e-5d5f-5976-947e-ed54e2e2b306
-- title:
--   Split Uniq: le one iff frac
-- statement:
--   The Split Uniq construction uses the le one iff frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CmFieldSplitPlaceEqOfPlaceEq.lean#L15-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CmFieldSplitPlaceEqOfPlaceEq.lean#L15-L76

import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_ef.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsReductionActionChosenPlaces
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_3b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldSplitPlaceEqOfPlaceEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.principalLevelFrame Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField ReciprocityTheory.Aut Formalism.AUTREP GlobalTheory.Mem.SRe GlobalTheory.LabPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM
noncomputable section
open GlobalTheory GlobalTheory.SplitUniq
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

theorem GlobalTheory.SplitUniq.le_one_iff_frac {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (ν : Valuation K Γ) (P : Ideal R)
    [P.IsPrime] (hP0 : P ≠ ⊥) (hle : ∀ r : R, ν (algebraMap R K r) ≤ 1)
    (hlt : ∀ r : R, ν (algebraMap R K r) < 1 ↔ r ∈ P) (x : K) :
    ν x ≤ 1 ↔ ∃ y s : R, s ∉ P ∧ x = algebraMap R K y / algebraMap R K s := by sorry
