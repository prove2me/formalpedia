-- Prove2me | Theorems.hex_4c.hex_07.Thm_GlobalTheory_SquareDict_AlgSmall_heisenbergDerivative_externalProduct_complexStructure
-- name    : GlobalTheory.SquareDict.AlgSmall.heisenbergDerivative_externalProduct_complexStructure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T08:21:54.755472+00:00
-- url     : https://prove2.me/theorems/4c07ca83-80be-57d9-bcac-9fe31278d10c
-- title:
--   Alg Small: heisenberg Derivative external Product complex Structure
-- statement:
--   The Alg Small construction uses the heisenberg Derivative external Product complex Structure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmallRouteDatumMemAlgebraicVectorsGridFrames.lean#L244-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmallRouteDatumMemAlgebraicVectorsGridFrames.lean#L244-L252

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

theorem GlobalTheory.SquareDict.AlgSmall.heisenbergDerivative_externalProduct_complexStructure (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (s : Matrix (Fin S.rank) (Fin S.rank) ℂ)
    (z : Matrix (Fin (U.rank + U'.rank)) (Fin S.rank) ℂ) {f : WO S U → ℂ} {g : WO S U' → ℂ}
    (hf : IsThetaFunO ψ S U f) (hg : IsThetaFunO ψ S U' g) :
    Formalism.IndefR.Datum.dRho (heisO ψ S (GlobalTheory.Doubling.hsum U U')) θ τ (cplxO s ((GlobalTheory.SquareComm.frSum B B').cart τ) z)
              (box2 f g) =
      box2 (Formalism.IndefR.Datum.dRho (heisO ψ S U) θ τ (cplxO s (B.cart τ) (prL _ _ * z)) f) g +
        box2 f (Formalism.IndefR.Datum.dRho (heisO ψ S U') θ τ (cplxO s (B'.cart τ) (prR _ _ * z)) g) := by sorry
