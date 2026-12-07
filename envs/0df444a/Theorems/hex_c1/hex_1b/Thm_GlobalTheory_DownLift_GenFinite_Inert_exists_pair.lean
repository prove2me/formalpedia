-- Prove2me | Theorems.hex_c1.hex_1b.Thm_GlobalTheory_DownLift_GenFinite_Inert_exists_pair
-- name    : GlobalTheory.DownLift.GenFinite.Inert.exists_pair
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T22:26:30.857573+00:00
-- url     : https://prove2.me/theorems/c11bbcdf-2847-50dd-a091-4c6de36a33ff
-- title:
--   Inert: exists pair
-- statement:
--   The Inert construction uses the exists pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionLocalGenerationInertPlaceOffLevel.lean#L172-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionLocalGenerationInertPlaceOffLevel.lean#L172-L251

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_4b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedLocalPairActsOnVacuaByHeisenbergComb
import Definitions.hex_66.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweUnramifiedAllVacua
import Definitions.hex_6c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnramifiedLocalPairOfInertWeilDatum
import Definitions.hex_aa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperspecialFixesAllChainVacuaAtInertPrime
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevels
import Definitions.hex_f7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatum
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevels
import Definitions.hex_0e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperspecialFixesVacuaGoodInertPlace
import Definitions.hex_c6.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLocalGenerationInertPlaceOffLevel
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenFinite GlobalTheory.DownLift.GenFinite.Inert
open GlobalTheory.Hk3
open GlobalTheory.InertLoc GlobalTheory.SplitScalar GlobalTheory.FinWeilO
variable {D : D7}
set_option maxHeartbeats 800000

theorem GlobalTheory.DownLift.GenFinite.Inert.exists_pair (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (P : Pl D.host.E) (hW : IsWeilDatumO ψ S T χS χT om)
    (hP : Formalism.DivisionValues.conjPl P = P) (hfix : VacFix ψ om P) (e : AE D) (he : IsPrimeIdem P e e) :
    ∃ (ϖ : LP D P) (σ : LP D P →+* LP D P) (q : ℕ) (δ : LP D P) (JS : GL (Fin S.rank) (LP D P)) (JT : GL (Fin T.rank) (LP D P))
      (ψ' : AddChar (LP D P) ℂ) (ρ : Matrix (Fin T.rank) (Fin S.rank) (LP D P) → Module.End ℂ (thetaSub ψ S T))
      (ω : Formalism.UG.UJ σ (JS : Matrix (Fin S.rank) (Fin S.rank) (LP D P)) ×
        Formalism.UG.UJ σ (JT : Matrix (Fin T.rank) (Fin T.rank) (LP D P)) →* Module.End ℂ (thetaSub ψ S T))
      (ιS : Formalism.UG.UJ σ (JS : Matrix (Fin S.rank) (Fin S.rank) (LP D P)) →* GA D S)
      (ιT : Formalism.UG.UJ σ (JT : Matrix (Fin T.rank) (Fin T.rank) (LP D P)) →* GA D T)
      (κ : Matrix (Fin T.rank) (Fin S.rank) (LP D P) → WO S T), LocPair ϖ σ q δ JS JT ψ' ρ ω ∧
      (∀ g, ιS g ∈ hyp S P ↔ (g : GL (Fin S.rank) (LP D P)) ∈ Formalism.UG.GLint (Fin S.rank) (Formalism.UG.intL _)) ∧
      (∀ g h (m : thetaSub ψ S T), ((ω (g, h) m : thetaSub ψ S T) : WO S T → ℂ) = om (ιS g, ιT h) m) ∧
      (∀ m : thetaSub ψ S T, LocVac ρ m ↔ IsVacAt ψ S T P m) ∧
      (∀ x (m : thetaSub ψ S T), (ρ x m : WO S T → ℂ) = heisO ψ S T (κ x) m) ∧ (∀ x, IsHalf e (κ x)) ∧
      ∀ u, IsHalf e u → ∃ x, κ x = u := by sorry
