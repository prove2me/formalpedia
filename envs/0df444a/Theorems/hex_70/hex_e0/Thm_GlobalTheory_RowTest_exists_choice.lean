-- Prove2me | Theorems.hex_70.hex_e0.Thm_GlobalTheory_RowTest_exists_choice
-- name    : GlobalTheory.RowTest.exists_choice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:27:26.354144+00:00
-- url     : https://prove2.me/theorems/70e00f21-4f58-54ac-b6aa-569c5aa52c97
-- title:
--   Row Test: exists choice
-- statement:
--   The Row Test construction uses the exists choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ExistsMatchOver.lean#L319-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ExistsMatchOver.lean#L319-L326

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTestLatUnique
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelPlusSubgroup
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsMatchOver
import Theorems.hex_04.hex_59.Thm_Formalism_IndefR_FWT_OMDat_exists_choice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus posDef_dual rowForm Cols)
open GlobalTheory GlobalTheory.RowTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable {R : RealDat D A Ks}
variable (ch : Choice R)

theorem GlobalTheory.RowTest.exists_choice (hL : R.toLevCh.Is A.μ0) (hch : R.IsChain) {sc : Consts} {G : GridData R.toLevCh sc} {W : G.Weil}
    (hW : W.Over R) (S : SumChoice W Set.univ) (cv : ChainVec R) :
    ∃ M rm rp n e, 0 < n ∧ M.IsRow ∧ rm.Over R ∧ ∀ ρ ξ c, Guard R → cv.w ≠ 0 →
      (∀ i j t, IsSquareConst W S.B rm t i j (c i j t)) → (⟨sc, G, W, M, ρ, ξ, cv, rm, S, rp, n, e, c⟩ : Choice R).IsBase := by sorry
