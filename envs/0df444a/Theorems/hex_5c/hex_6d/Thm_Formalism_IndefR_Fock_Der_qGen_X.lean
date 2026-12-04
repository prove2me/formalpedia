-- Prove2me | Theorems.hex_5c.hex_6d.Thm_Formalism_IndefR_Fock_Der_qGen_X
-- name    : Formalism.IndefR.Fock.Der.qGen_X
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:30:39.053495+00:00
-- url     : https://prove2.me/theorems/5c6dd567-e95b-5af1-97fe-5a02e90f5ab6
-- title:
--   Der: q Gen X
-- statement:
--   The Der construction uses the q Gen X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L892-L921
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L892-L921

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {σ K : Type} [DecidableEq σ] [Fintype K] [DecidableEq K]

theorem Formalism.IndefR.Fock.Der.qGen_X (ι : K → σ) (hι : Function.Injective ι) (M N : K → K → ℂ) (j : K) (P : MvPolynomial σ ℂ) :
    qGen ι M N (MvPolynomial.X (ι j) * P) - MvPolynomial.X (ι j) * qGen ι M N P =
      ∑ k, (MvPolynomial.C (M k j) * MvPolynomial.X (ι k) * P -
        MvPolynomial.C (starRingEnd ℂ (N j k) / 2) * MvPolynomial.pderiv (ι k) P -
        MvPolynomial.C (starRingEnd ℂ (N k j) / 2) * MvPolynomial.pderiv (ι k) P) := by sorry
