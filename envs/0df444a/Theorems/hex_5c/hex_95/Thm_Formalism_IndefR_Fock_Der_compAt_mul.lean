-- Prove2me | Theorems.hex_5c.hex_95.Thm_Formalism_IndefR_Fock_Der_compAt_mul
-- name    : Formalism.IndefR.Fock.Der.compAt_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:29:19.712725+00:00
-- url     : https://prove2.me/theorems/5c95b46a-c99f-5a4b-b06e-9257f15d9103
-- title:
--   Der: comp At mul
-- statement:
--   The Der construction uses the comp At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L1242-L1245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L1242-L1245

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
open Formalism.IndefR.Fock.DRho
open scoped TensorProduct

theorem Formalism.IndefR.Fock.Der.compAt_mul {m k n : ℕ} (ρ : D.what₂.Tau) (A : Matrix (Fin m) (Fin k) (AE D)) (B : Matrix (Fin k) (Fin n) (AE D)) :
    compAt (Eqv.thetaC D) ρ (A * B) = compAt (Eqv.thetaC D) ρ A * compAt (Eqv.thetaC D) ρ B := by sorry
