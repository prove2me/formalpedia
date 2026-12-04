-- Prove2me | Theorems.hex_d9.hex_12.Thm_Formalism_IndefR_Fock_Der_qGen_D
-- name    : Formalism.IndefR.Fock.Der.qGen_D
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:32:39.287233+00:00
-- url     : https://prove2.me/theorems/d9123397-5327-54e8-a506-76d53ba6690d
-- title:
--   Der: q Gen D
-- statement:
--   The Der construction uses the q Gen D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L923-L950
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L923-L950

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

theorem Formalism.IndefR.Fock.Der.qGen_D (ι : K → σ) (hι : Function.Injective ι) (M N : K → K → ℂ) (j : K) (P : MvPolynomial σ ℂ) :
    qGen ι M N (MvPolynomial.pderiv (ι j) P) - MvPolynomial.pderiv (ι j) (qGen ι M N P) =
      ∑ k, (-(MvPolynomial.C (M j k) * MvPolynomial.pderiv (ι k) P) -
        MvPolynomial.C (N j k / 2) * MvPolynomial.X (ι k) * P - MvPolynomial.C (N k j / 2) * MvPolynomial.X (ι k) * P) := by sorry
