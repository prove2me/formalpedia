-- Prove2me | Theorems.hex_8b.hex_80.Thm_GlobalTheory_WeilReal_QuadAlg_aK_apply
-- name    : GlobalTheory.WeilReal.QuadAlg.aK_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:44:00.913509+00:00
-- url     : https://prove2.me/theorems/8b803e1d-b553-584f-95d0-58eb31ffe594
-- title:
--   Quad Alg: a K apply
-- statement:
--   The Quad Alg construction uses the a K apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L199-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L199-L202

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

theorem GlobalTheory.WeilReal.QuadAlg.aK_apply (X : Matrix (Fin n) (Fin n) ℂ) (Y : Matrix (Fin m) (Fin m) ℂ) (k l : Fin m × Fin n) :
    aK X Y k l = (if k.2 = l.2 then Y k.1 l.1 else 0) - (if k.1 = l.1 then X l.2 k.2 else 0) := by sorry
