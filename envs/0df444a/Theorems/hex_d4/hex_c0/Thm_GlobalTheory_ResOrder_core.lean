-- Prove2me | Theorems.hex_d4.hex_c0.Thm_GlobalTheory_ResOrder_core
-- name    : GlobalTheory.ResOrder.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:36:03.526059+00:00
-- url     : https://prove2.me/theorems/d4c0cd83-67a9-5afb-ac91-0771bf8a1b17
-- title:
--   Res Order: core
-- statement:
--   The Res Order construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualSelmerDeterminantOrderBound.lean#L118-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualSelmerDeterminantOrderBound.lean#L118-L322

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTwistedSelmerAuxprimesOfMatrixAndBounds
import Definitions.hex_80.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotXPowSuccDvdDetOfFirstOrderKernelEqZeroStatement
import Definitions.hex_b1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNotXPowDvdAdjugateOfFirstOrderKernelStatement
import Definitions.hex_0f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LaurentDegenerationFirstOrderKernelStatement
import Definitions.hex_d9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankKerMapLeOfFirstOrderKernelExtStatement
import Definitions.hex_dd.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitCoeffOfNotXPowDvdLineStatement
import Definitions.hex_36.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameLocalRelationDualNumberCocycleStatement
import Definitions.hex_ad.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAndResidualTrivComplexConjStatement
import Definitions.hex_1b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelaxedResidualSelmerMemUnrelaxedStatement
import Definitions.hex_a9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixComputesTwistedSelmerResidualTransferStatement
import Definitions.hex_0e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerDeterminantOrderBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory.TwistDet
open GlobalTheory GlobalTheory.ResOrder
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (s : X.Sig i)
set_option maxHeartbeats 1000000

theorem GlobalTheory.ResOrder.core (hT : TameQuotient) (hG : GalHyp bkP i s) (hF : FirstHalf i s) (hR : Recip bkP i s)
    {M R : ℕ} {P : Fin R ⊕ Fin R → PlE D.host} {d : Fin R ⊕ Fin R → (GE N →* Multiplicative (ZMod (X.l i ^ M)))}
    {φ φ' : Fin R → GE N} {Q : Finset (PlE D.host)} (hM : 1 ≤ M) (hP : Position i s M P d φ φ') (hQ : IsQ P Q)
    {a : ℕ} (Φ : Matrix (Fin a) (Fin a) (MvPolynomial (Fin R ⊕ Fin R) (X.O0 i)))
    (hC : Computes bkP i s M d Q (Φ.map (toLam X i M (Fin R ⊕ Fin R)))) {e : ℕ} (he : e ≤ 1)
    (hcor : Corank bkP i s φ φ' e) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra (X.O0 i) K) (b : Fin R ⊕ Fin R → K) (Ψ : Matrix (Fin a) (Fin a) (Polynomial K)),
      IsRes i K ∧ Ψ = Φ.map (MvPolynomial.aeval fun q => Polynomial.C (b q) * Polynomial.X) ∧
      (∀ x0 x1 : Fin (e + 1) → Fin a → K, (∀ j, (Ψ.map fun p => p.coeff 0).mulVec (x0 j) = 0 ∧
        (Ψ.map fun p => p.coeff 1).mulVec (x0 j) + (Ψ.map fun p => p.coeff 0).mulVec (x1 j) = 0) →
        ¬ LinearIndependent K x0) ∧
      Module.finrank K (LinearMap.ker (Ψ.map fun p => p.coeff 0).mulVecLin) ≤ 2 * D.R.r * R + e := by sorry
