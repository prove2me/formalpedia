-- Prove2me | Theorems.hex_a1.hex_73.Thm_GlobalTheory_WeilReal_QuadAlg_sL_mul
-- name    : GlobalTheory.WeilReal.QuadAlg.sL_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:44:38.8283+00:00
-- url     : https://prove2.me/theorems/a1738a57-6df9-5765-a7bb-ac32b584f1e2
-- title:
--   Quad Alg: s L mul
-- statement:
--   The Quad Alg construction uses the s L mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L215-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L215-L218

import Mathlib
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Definitions.hex_28.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PderivComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeilReal GlobalTheory.WeilReal.QuadAlg
open Matrix MvPolynomial
open scoped ComplexConjugate
open Formalism.BasicNotions Formalism.IndefR.Datum Formalism.IndefR.Fock.Sk GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
variable {m n : ℕ}

theorem GlobalTheory.WeilReal.QuadAlg.sL_mul (pS pT : ℕ) (k l : Fin m × Fin n) :
    sL pS pT k * sL pS pT l = if (pp pS pT k ↔ pp pS pT l) then 1 else -1 := by sorry
