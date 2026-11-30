-- Prove2me | Theorems.hex_d8.hex_0c.Thm_GlobalTheory_ClassFin_OrbitProper_adj_mul
-- name    : GlobalTheory.ClassFin.OrbitProper.adj_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:14:33.635433+00:00
-- url     : https://prove2.me/theorems/d80cfbe8-9164-414b-bdd8-8a06b84e1a1a
-- title:
--   Orbit Proper: adj mul
-- statement:
--   The Orbit Proper construction uses the adj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorSLOrbitMapProperOfIsClosed.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorSLOrbitMapProperOfIsClosed.lean#L78-L79

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d5.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorSLOrbitMapProperOfIsClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.OrbitProper
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {m : ℕ} (d : Fin m → ℕ)

theorem GlobalTheory.ClassFin.OrbitProper.adj_mul {y : Matrix ι ι ℂ} (hy : y.det = 1) : y.adjugate * y = 1 := by sorry
