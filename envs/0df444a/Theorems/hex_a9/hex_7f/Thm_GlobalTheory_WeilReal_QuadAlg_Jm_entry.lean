-- Prove2me | Theorems.hex_a9.hex_7f.Thm_GlobalTheory_WeilReal_QuadAlg_Jm_entry
-- name    : GlobalTheory.WeilReal.QuadAlg.Jm_entry
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:52:48.829481+00:00
-- url     : https://prove2.me/theorems/a97f8017-55bb-595e-a1fa-f18436d3e8ac
-- title:
--   Quad Alg: Jm entry
-- statement:
--   The Quad Alg construction uses the Jm entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L283-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L283-L285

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

theorem GlobalTheory.WeilReal.QuadAlg.Jm_entry {a b : ℕ} (ε : Fin a → Bool) (ε' : Fin b → Bool) (W : Matrix (Fin a) (Fin b) ℂ) (i : Fin a) (j : Fin b) :
    (Formalism.REAL.Jm ε * W * Formalism.REAL.Jm ε') i j = sgn (ε i) * W i j * sgn (ε' j) := by sorry
