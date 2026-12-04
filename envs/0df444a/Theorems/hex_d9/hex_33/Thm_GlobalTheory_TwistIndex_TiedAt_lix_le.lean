-- Prove2me | Theorems.hex_d9.hex_33.Thm_GlobalTheory_TwistIndex_TiedAt_lix_le
-- name    : GlobalTheory.TwistIndex.TiedAt.lix_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:47:34.300962+00:00
-- url     : https://prove2.me/theorems/d933ca47-c2f1-5bf0-abf7-e6815bca2214
-- title:
--   Tied At: lix le
-- statement:
--   The Tied At construction uses the lix le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LeafTW1OfAllConjugatesGood.lean#L393-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LeafTW1OfAllConjugatesGood.lean#L393-L409

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_ae.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PlaceBelowAllPowers
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_4d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafTW1OfAllConjugatesGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwistIndex
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.OnTies GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers
open GlobalTheory.IndefiniteRowSideFullHecke.ToricLatticeDenominators (FmExt)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T0 : Type} (A : FamIn D.what₂.LL Γ Pl0 T0 D.R.m)
variable {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
variable {A}

theorem GlobalTheory.TwistIndex.TiedAt.lix_le {c : NChoice D} {E : IntegralHeckeForms.XD D} {O : OnObj S P oc} {v : HeightOneSpectrum (𝓞 D.what₂.LL)} {i : Bs.J}
    {ι : Fin D.R.m} (t : TiedAt A c E O v i ι)
    (hM : Formalism.EigenvalueLevelCeiling.IsLatIn (O.Zg i) (Formalism.EigenvalueLevelCeiling.cut (O.Zg i) (O.Ms i))) (hΘ : Formalism.EigenvalueLevelCeiling.IsLatIn (O.Zg i) (O.eJ v i))
    (h0 : IntegralHeckeForms.IsLatIn (IntegralHeckeForms.eTh D.nexp (c.twI (D.plEq.symm v)) ((ι : ℕ) + 1) (c.sd (D.plEq.symm v)) (IntegralHeckeForms.SgJ D.nexp E _ _ _))
      ((IntegralHeckeForms.V0 D.nexp _ _ _).restrictScalars _))
    {ε : ℝ} (h1 : PartBAt D.nexp E (c.twI (D.plEq.symm v)) ((ι : ℕ) + 1) (c.sd (D.plEq.symm v)) (c.k' (D.plEq.symm v))
      (c.Q (D.plEq.symm v)) (chosenChar c (D.plEq.symm v)) ε) :
    (Formalism.EigenvalueLevelCeiling.lix v (Formalism.EigenvalueLevelCeiling.cut (O.Zg i) (O.Ms i)) (O.X₃ v i) : ℝ) ≤
      (Formalism.EigenvalueLevelCeiling.lix v (Formalism.EigenvalueLevelCeiling.cut (O.Zg i) (O.Ms i)) (O.eJ v i) : ℝ) + (Formalism.EigenvalueLevelCeiling.ramw v : ℝ) * ε := by sorry
