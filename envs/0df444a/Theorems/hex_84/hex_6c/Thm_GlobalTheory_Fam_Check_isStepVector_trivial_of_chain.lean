-- Prove2me | Theorems.hex_84.hex_6c.Thm_GlobalTheory_Fam_Check_isStepVector_trivial_of_chain
-- name    : GlobalTheory.Fam.Check.isStepVector_trivial_of_chain
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T02:30:35.316071+00:00
-- url     : https://prove2.me/theorems/846ca134-d5a0-5aa9-a1f6-a70bae0278f1
-- title:
--   Check: is Step Vector trivial of chain
-- statement:
--   The Check construction uses the is Step Vector trivial of chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/NotUnitRatioBase.lean#L103-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/NotUnitRatioBase.lean#L103-L105

import Mathlib
import Definitions.hex_2c.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotBadPrimeBase
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_5f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingLevelsAndStepsHaarMeasuresExist
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotUnitRatioBase
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.Core.Rk.Top GlobalTheory.Core.Rk.Top.Model
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fam GlobalTheory.Fam.Check
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks]
  [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {P : LevelP R.Pg D.R.r ℂ} {u : D.what₂.Word} {g : _root_.GlobalTheory.Fam.Geo D}

theorem GlobalTheory.Fam.Check.isStepVector_trivial_of_chain (hv : R.chain_vY) (t : T) (j : ℕ) (hj : j + 1 < D.R.m) :
    IsStepVecOf R.ψ R.θ (Yc D j) (Yc D (j + 1)) (cart (R.MY j)) (cart (R.MY (j + 1))) (R.ΛY j)
      (R.ΛY (j + 1)) (R.βY j) (R.βY (j + 1)) (R.datYt t j R.triv) (R.chi (j + 1)) (R.Q t) (R.xiR t) (R.vac j) (R.vY t j) := by sorry
