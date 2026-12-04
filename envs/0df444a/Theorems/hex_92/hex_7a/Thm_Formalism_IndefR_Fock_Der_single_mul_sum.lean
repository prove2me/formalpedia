-- Prove2me | Theorems.hex_92.hex_7a.Thm_Formalism_IndefR_Fock_Der_single_mul_sum
-- name    : Formalism.IndefR.Fock.Der.single_mul_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:30:45.620613+00:00
-- url     : https://prove2.me/theorems/927a447a-d5d3-59c3-8f63-eace9c6b4e4a
-- title:
--   Der: single mul sum
-- statement:
--   The Der construction uses the single mul sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L1010-L1012
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L1010-L1012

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
variable {m n : ℕ}

theorem Formalism.IndefR.Fock.Der.single_mul_sum {p q r : ℕ} (Y : Matrix (Fin q) (Fin r) ℂ) (j : Fin p) (d : Fin q) (i : Fin p) (c : Fin r) :
    (Matrix.single j d (1 : ℂ) * Y) i c = if j = i then Y d c else 0 := by sorry
