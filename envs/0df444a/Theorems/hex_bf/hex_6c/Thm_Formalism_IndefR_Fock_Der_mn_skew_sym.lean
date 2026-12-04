-- Prove2me | Theorems.hex_bf.hex_6c.Thm_Formalism_IndefR_Fock_Der_mn_skew_sym
-- name    : Formalism.IndefR.Fock.Der.mn_skew_sym
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:44:32.399039+00:00
-- url     : https://prove2.me/theorems/bf6c3ffe-c954-5cd1-92de-46028fad89b5
-- title:
--   Der: mn skew sym
-- statement:
--   The Der construction uses the mn skew sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L1014-L1062
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L1014-L1062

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

theorem Formalism.IndefR.Fock.Der.mn_skew_sym {pS pT : ℕ} {GS sS BS XS : Matrix (Fin n) (Fin n) ℂ} {GT sT BT XT : Matrix (Fin m) (Fin m) ℂ}
    (hS : IsONBasis GS sS BS pS) (hT : IsONBasis GT sT BT pT) (hXS : XSᴴ * GS + GS * XS = 0)
    (hXT : XTᴴ * GT + GT * XT = 0) (k l : Fin m × Fin n) :
    mCoef sS BS XS sT BT XT pS pT l k = -starRingEnd ℂ (mCoef sS BS XS sT BT XT pS pT k l) ∧
      nCoef sS BS XS sT BT XT pS pT l k = nCoef sS BS XS sT BT XT pS pT k l := by sorry
