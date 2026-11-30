-- Prove2me | Theorems.hex_73.hex_5a.Thm_GlobalTheory_LocArith_norm_eq_one_of_v_eq_zero
-- name    : GlobalTheory.LocArith.norm_eq_one_of_v_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:53:37.901824+00:00
-- url     : https://prove2.me/theorems/735a419b-b77f-5cb4-9657-311e051d599e
-- title:
--   Loc Arith: norm eq one of v eq zero
-- statement:
--   The Loc Arith construction uses the norm eq one of v eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormEqOneOfVEqZero.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormEqOneOfVEqZero.lean#L20-L35

import Mathlib
import Definitions.hex_35.hex_72.Def_Formalism_LocalToGlobal_LocalInduction_BridgeInd
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_45.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEqOneOfVEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.LocArith
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LocArith.norm_eq_one_of_v_eq_zero (P : LocPrime l) (LL : FinExt l) (y : ↥LL.1) (hy : P.v LL y = 0) :
    ‖((y : ↥LL.1) : Om l)‖ = 1 := by sorry
