-- Prove2me | Theorems.hex_b8.hex_21.Thm_GlobalTheory_IwaParab_exists_unip_mul
-- name    : GlobalTheory.IwaParab.exists_unip_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:02:22.297349+00:00
-- url     : https://prove2.me/theorems/b821b506-ce01-5d90-b7fc-491776a506c5
-- title:
--   Iwa Parab: exists unip mul
-- statement:
--   The Iwa Parab construction uses the exists unip mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicIwasawaMaximalParabolicFiniteReps.lean#L34-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicIwasawaMaximalParabolicFiniteReps.lean#L34-L110

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_c1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLIwasawaDecompositionStandardParabolic
import Definitions.hex_9e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IwasawaDecompositionFiniteAdelesGL
import Definitions.hex_91.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompactIntegralGLFiniteAdeles
import Definitions.hex_96.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicIwasawaMaximalParabolicFiniteReps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.IwaParab

theorem GlobalTheory.IwaParab.exists_unip_mul {R : Type} [CommRing R] (a r : ℕ) (g : GL (Fin a) R)
    (hg : ∀ i j : Fin a, (j : ℕ) < r → r ≤ (i : ℕ) → g.1 i j = 0) :
    ∃ (y : BlockIx a r → R) (m : GL (Fin a) R),
      (∀ i j : Fin a, ((i : ℕ) < r ↔ (j : ℕ) < r) ∨ m.1 i j = 0) ∧ g = unip y * m := by sorry
