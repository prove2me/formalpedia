-- Prove2me | Theorems.hex_87.hex_37.Thm_GlobalTheory_LevelForms_levelW_of_idem
-- name    : GlobalTheory.LevelForms.levelW_of_idem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:31:32.134494+00:00
-- url     : https://prove2.me/theorems/8737bb09-fa50-5de4-9691-5d4783ea30b2
-- title:
--   Level Forms: level W of idem
-- statement:
--   The Level Forms construction uses the level W of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EOpEqAsAlgebraHom.lean#L261-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EOpEqAsAlgebraHom.lean#L261-L270

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_51.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeEigenfunctionOfLiftableElement
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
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
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Arith
open GlobalTheory GlobalTheory.LevelForms
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.LevelForms.levelW_of_idem (R : RealDat D A Ks) (F : Face D A) (hU : R.LUnif) (hW : R.models_HW)
    (h1 : ∀ i, (R.FW i).eOp (fun g => (idemOf A.X).coeff g) ∘ₗ (R.FW i).eOp (fun g => (idemOf A.X).coeff g) =
      (R.FW i).eOp (fun g => (idemOf A.X).coeff g))
    (h2 : ∀ i g, (R.FW i).eOp (fun g => (idemOf A.X).coeff g) ∘ₗ (R.FW i).ρ g =
      (R.FW i).ρ g ∘ₗ (R.FW i).eOp (fun g => (idemOf A.X).coeff g)) : R.LLevelW F := by sorry
