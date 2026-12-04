-- Prove2me | Theorems.hex_bf.hex_4d.Thm_GlobalTheory_LevelsProd_levels_entries
-- name    : GlobalTheory.LevelsProd.levels_entries
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:46:04.423837+00:00
-- url     : https://prove2.me/theorems/bf4d06a7-8ee8-58af-bb85-0f9f3594fdb6
-- title:
--   Levels Prod: levels entries
-- statement:
--   The Levels Prod construction uses the levels entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LevelsReadOnProductPrimeFieldGL.lean#L119-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LevelsReadOnProductPrimeFieldGL.lean#L119-L161

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionEqZeroOfNoLift
import Definitions.hex_ca.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelsReadOnProductPrimeFieldGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Polynomial
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevelsProd
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}

theorem GlobalTheory.LevelsProd.levels_entries (h : R.grp_levels F) (b : Bool) :
    ∃ (ψ0 : ∀ PP : Pl D.host.E, AddChar (kP PP) ℂ) (π : Equiv.Perm (Fin D.R.r)), IsGenericPsi R.Pg ψ0 ∧
      (∀ g, g ∈ (R.levR F b).H ↔ ∀ PP, MemK b D.R.rS D.R.k fun a c => (g PP).val (π a) (π c)) ∧
      ∀ g hg, (((R.levR F b).chi ⟨g, hg⟩ : ℂˣ) : ℂ) =
        ∏ PP : R.Pg, ψ0 PP.1 (sumK b D.R.rS D.R.k fun a c => (g PP).val (π a) (π c)) := by sorry
