-- Prove2me | Theorems.hex_4b.hex_8d.Thm_GlobalTheory_RawLiftTrans_exists_doubleCoset_sum
-- name    : GlobalTheory.RawLiftTrans.exists_doubleCoset_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:52:19.561673+00:00
-- url     : https://prove2.me/theorems/4b8dbcf9-fa16-548c-8af0-b3540405c0c4
-- title:
--   Raw Lift Trans: exists double Coset sum
-- statement:
--   The Raw Lift Trans construction uses the exists double Coset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormIntegralStarMulSqLe.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormIntegralStarMulSqLe.lean#L47-L50

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_a1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelSubgroupRestrictedProductOfLawsStatement
import Definitions.hex_4f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffHeckePolyOfComplex
import Definitions.hex_91.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetSumFundamentalDomain
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_ae.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermitiStatement
import Definitions.hex_7a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormIntegralStarMulSqLeMulStatement
import Definitions.hex_3a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteLocalDoubleCosetRepresentativesStatement
import Definitions.hex_f0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalHeckeSumPreservesPrincipalLevelFormsStatement
import Definitions.hex_7b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubleCosetHeckeSumPreservesPrincipalFormsStatement
import Definitions.hex_5e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormIntegralStarMulSqLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory GlobalTheory.RawLiftTrans
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {i : Fin D.R.m}

theorem GlobalTheory.RawLiftTrans.exists_doubleCoset_sum (hLP : LevProd R i) (γ : GA D (Wc D i)) (hγ : γ ∈ GfC (Wc D i)) :
    ∃ C : Finset (GA D (Wc D i)), C.Nonempty ∧ (∀ δ ∈ C, ∃ k ∈ levW R i, δ = k * γ) ∧
      ∀ T ∈ R.Wall i (sg0 D A), heckeOn (R.MW i (sg0 D A)) C T ∈ R.Wall i (sg0 D A) := by sorry
