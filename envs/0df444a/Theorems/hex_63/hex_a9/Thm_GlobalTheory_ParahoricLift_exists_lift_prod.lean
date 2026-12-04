-- Prove2me | Theorems.hex_63.hex_a9.Thm_GlobalTheory_ParahoricLift_exists_lift_prod
-- name    : GlobalTheory.ParahoricLift.exists_lift_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:00:57.331033+00:00
-- url     : https://prove2.me/theorems/63a99b8d-f53a-5e92-901d-f15ed04414f7
-- title:
--   Parahoric Lift: exists lift prod
-- statement:
--   The Parahoric Lift construction uses the exists lift prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParahoricLevelLiftsExist.lean#L516-L554
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParahoricLevelLiftsExist.lean#L516-L554

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_a5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicUnitarySplitPlaceComponent
import Definitions.hex_bd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialOfSplitPlaceStabilizer
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ParahoricLift
open GlobalTheory.LevSplit Formalism.L2.NTheta
variable {D : D7}

theorem GlobalTheory.ParahoricLift.exists_lift_prod (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank)
    (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (N : ℕ) (hB : IsBaseFrame V β Λ N)
    (hc : ∀ PP ∈ L.Pg, ∀ PP', PP' ∈ L.Pg ∨ PP' ∈ L.Q → ¬ Lev.IsConjPl PP PP') (hd : Disjoint L.Pg L.Q)
    (g0 : G0 L.Pg L.r) :
    ∃ (e : L.Pg → Formalism.L2.Theta.AE D) (κ : L.Pg → GA D V),
      (∀ PP : L.Pg, IsIdemAt (e PP) PP.1 ∧ Formalism.L2.Theta.SuppAt (e PP) V (κ PP) ∧ κ PP ∈ GfC V ∧ finE V (κ PP) ∈ St β ∧
        redFn β PP.1 (finE V (κ PP)) = diagOne L.hr (g0 PP) ∧
        ∀ PP', PP' ∈ L.Pg ∨ PP' ∈ L.Q → PP' ≠ PP.1 → redFn β PP' (finE V (κ PP)) = 1) ∧
      ∀ l : List L.Pg, l.Nodup → (∀ PP, PP ∈ l) → IsLevelLift V β L g0 (l.map κ).prod ∧
        (∀ PP : L.Pg, redFn β PP.1 (finE V (l.map κ).prod) = diagOne L.hr (g0 PP)) ∧
        ∀ PP ∈ L.Q, redFn β PP (finE V (l.map κ).prod) = 1 := by sorry
