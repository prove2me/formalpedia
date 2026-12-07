-- Prove2me | Theorems.hex_cb.hex_85.Thm_GlobalTheory_Mem_Col2_MemChart_chart_of
-- name    : GlobalTheory.Mem.Col2.MemChart.chart_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:00:37.386804+00:00
-- url     : https://prove2.me/theorems/cb851ad8-3d1a-511f-a81c-5b8997abe2f1
-- title:
--   Mem Chart: chart of
-- statement:
--   The Mem Chart construction uses the chart of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMemberStepCharts.lean#L458-L486
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMemberStepCharts.lean#L458-L486

import Mathlib
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SetStab
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPDivOfUnit
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_6d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoratedLatticeDiagonalBasePointMulStatement
import Definitions.hex_d9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrimeStatement
import Definitions.hex_85.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetInFramesEqIffReductionEqStatement
import Definitions.hex_d2.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnPointEqOfDecoAndCosetReductionStatement
import Definitions.hex_9d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCouplingCosetWithGivenReductionStatement
import Definitions.hex_14.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicPointDecoratedLatticeAllTwistsStatement
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberStepCharts
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_6f.hex_87.Thm_GlobalTheory_ThetaConj_CjF_bar
import Theorems.hex_2e.hex_3d.Thm_GlobalTheory_ThetaConj_GalRel_bar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.MemChart
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
set_option maxHeartbeats 1000000

theorem GlobalTheory.Mem.Col2.MemChart.chart_of (hI : I.Ok) (hP : TC.Pins B X) (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word) (i : ℕ) (hi : i ≤ B.R.m)
    (c₀ : (I.stp u I.mu0 i).Cl) (p : (I.stp u I.mu0 i).Cl → Prop)
    (hp : ∀ c, p c ↔ c.1 = c₀.1 ∧ bar (rpI I u i c) = bar (rpI I u i c₀)) :
    ∃ K : LevelChart (I.rec7 l Z) (B.T u) (badG (I.rec7 l Z)) i hi (fun c : {c // p c} => (I.chain l u I.mu0).stab i c.1)
      (fun c => latCrd (I.rec7 l Z) i hi (I.latAt u I.mu0 i c.1)),
      K.lev.Lb = baseLb B.fields.E (B.R.N i) ((B.primes X).vT u) ∧
      (id K.lev.U : Subgroup (GA B (B.R.N i))) = levU (F := B.host.F) B.sp.cm (B.R.N i) ((B.primes X).vT u) (B.primes X).vGs (chG (lvG I i c₀.1) (bar (rpI I u i c₀))) ∧
      (∀ (x : K.lev.U) (h : (id x.1 : GA B (B.R.N i)) ∈ levU (F := B.host.F) B.sp.cm (B.R.N i) ((B.primes X).vT u) (B.primes X).vGs (chG (lvG I i c₀.1) (bar (rpI I u i c₀)))),
        K.lev.chi x = levTyp (F := B.host.F) (hc := B.sp.cm) (chLam (X := B.fields) B.embLL (lvG I i c₀.1) (bar (rpI I u i c₀))) ⟨id x.1, h⟩) ∧
      (∀ c, (K.y c).1 = I.yStd u i c.1) ∧ ∀ c a, (K.stabI c a).1 = (I.stp u I.mu0 i).gam c.1.1 a.1 := by sorry
