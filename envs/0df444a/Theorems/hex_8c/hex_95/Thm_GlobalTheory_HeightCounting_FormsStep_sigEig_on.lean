-- Prove2me | Theorems.hex_8c.hex_95.Thm_GlobalTheory_HeightCounting_FormsStep_sigEig_on
-- name    : GlobalTheory.HeightCounting.FormsStep.sigEig_on
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:45:18.702382+00:00
-- url     : https://prove2.me/theorems/8c95b245-60ee-5ea1-a0de-bf4ab80700b2
-- title:
--   Forms Step: sig Eig on
-- statement:
--   The Forms Step construction uses the sig Eig on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSignatureDataSpan.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSignatureDataSpan.lean#L51-L55

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_c6.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeInIsotypicSupStatement
import Definitions.hex_86.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeInfLatticeEqSubspaceStatement
import Definitions.hex_75.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedLatticeFinitelyGeneratedSpanning
import Definitions.hex_17.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSignatureDataSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX
  GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep
variable (D : D7) (T : TwR D.LL0 D.nd) {S : RatDat D.ntw} (In : RatIn D S)

theorem GlobalTheory.HeightCounting.FormsStep.sigEig_on (i : T.Tw) (x : SigIdx D T In i) (k : ℕ) (P : PlE D.host) (h : sigVal D T i k P) :
    algebraMap (T.O i) (FractionRing (T.O i)) (sigEig D T In i x k P) = sigLam D T In i x.1.1 x.1.2.1 x.1.2.2 k P := by sorry
