-- Prove2me | Theorems.hex_74.hex_f2.Thm_GlobalTheory_SquareDict_AlgSmall_creationOperator_externalProductOnHermitianSum
-- name    : GlobalTheory.SquareDict.AlgSmall.creationOperator_externalProductOnHermitianSum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T08:19:59.567199+00:00
-- url     : https://prove2.me/theorems/74f2f67a-d509-5404-b504-c895c4acda14
-- title:
--   Alg Small: creation Operator external Product On Hermitian Sum
-- statement:
--   The Alg Small construction uses the creation Operator external Product On Hermitian Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmallRouteDatumMemAlgebraicVectorsGridFrames.lean#L272-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmallRouteDatumMemAlgebraicVectorsGridFrames.lean#L272-L282

import Mathlib
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsGridFr
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsConjAdjointPullbackBijection
import Definitions.hex_03.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPolynomialFockThetaVectorOrthogonalBoxProduct
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
import Definitions.hex_23.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawOneSourceOrthogonalSumTargets
import Definitions.hex_3e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSquareProductRouteBEqExternalProduct
import Definitions.hex_b6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallRouteCombinationMulLiftByDegree
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_e7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallRouteDatumMemAlgebraicVectorsGridFrames
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.RouteSeesaw GlobalTheory.ChainFr
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.SquareDict GlobalTheory.SquareDict.AlgSmall
open GlobalTheory.FockAdjoint GlobalTheory.PairLift
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
variable {S V : HSp D}
variable {U U' : HSp D} (B : Fr U) (B' : Fr U') (τ : D.what₂.Tau)

theorem GlobalTheory.SquareDict.AlgSmall.creationOperator_externalProductOnHermitianSum (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (A : Fr S)
    (z : Matrix (Fin (U.rank + U'.rank)) (Fin S.rank) ℂ) {f : WO S U → ℂ} {g : WO S U' → ℂ}
    (hf : IsThetaFunO ψ S U f) (hg : IsThetaFunO ψ S U' g) :
    aPlus (heisO ψ S (GlobalTheory.Doubling.hsum U U')) θ τ (cplxO (A.cart τ) ((GlobalTheory.SquareComm.frSum B B').cart τ)) z (box2 f g) =
      box2 (aPlus (heisO ψ S U) θ τ (cplxO (A.cart τ) (B.cart τ)) (prL _ _ * z) f) g +
        box2 f (aPlus (heisO ψ S U') θ τ (cplxO (A.cart τ) (B'.cart τ)) (prR _ _ * z) g) := by sorry
