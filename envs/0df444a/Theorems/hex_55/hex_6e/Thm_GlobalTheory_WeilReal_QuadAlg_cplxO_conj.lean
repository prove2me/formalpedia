-- Prove2me | Theorems.hex_55.hex_6e.Thm_GlobalTheory_WeilReal_QuadAlg_cplxO_conj
-- name    : GlobalTheory.WeilReal.QuadAlg.cplxO_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:34:55.667139+00:00
-- url     : https://prove2.me/theorems/556ea828-1d83-5da0-87dc-543b6b3e60e8
-- title:
--   Quad Alg: cplx O conj
-- statement:
--   The Quad Alg construction uses the cplx O conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L254-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L254-L264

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
variable {sS BS XS : Matrix (Fin n) (Fin n) ℂ} {sT BT XT : Matrix (Fin m) (Fin m) ℂ} {pS pT : ℕ}

theorem GlobalTheory.WeilReal.QuadAlg.cplxO_conj (hS : IsUnit BS.det) (hsS : sS * BS = BS * Formalism.REAL.Jm (sgB pS))
    (hsT : sT * BT = BT * Formalism.REAL.Jm (sgB pT)) (W : Matrix (Fin m) (Fin n) ℂ) :
    cplxO sS sT (BT * W * BS⁻¹) = BT * (Complex.I • ((Formalism.REAL.Jm (sgB pT) : Matrix (Fin m) (Fin m) ℂ) * W *
      (Formalism.REAL.Jm (sgB pS) : Matrix (Fin n) (Fin n) ℂ))) * BS⁻¹ := by sorry
