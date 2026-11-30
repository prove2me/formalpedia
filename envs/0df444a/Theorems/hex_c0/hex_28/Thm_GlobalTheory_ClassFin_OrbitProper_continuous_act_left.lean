-- Prove2me | Theorems.hex_c0.hex_28.Thm_GlobalTheory_ClassFin_OrbitProper_continuous_act_left
-- name    : GlobalTheory.ClassFin.OrbitProper.continuous_act_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:16:29.682367+00:00
-- url     : https://prove2.me/theorems/c0283ed4-97d4-4b6e-bc82-2b0b988eccb1
-- title:
--   Orbit Proper: continuous act left
-- statement:
--   The Orbit Proper construction uses the continuous act left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorSLOrbitMapProperOfIsClosed.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorSLOrbitMapProperOfIsClosed.lean#L43-L46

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
omit [DecidableEq ι]

theorem GlobalTheory.ClassFin.OrbitProper.continuous_act_left (y : Matrix ι ι ℂ) : Continuous (fun t : TIdx ι d → ℂ => act d t y) := by sorry
