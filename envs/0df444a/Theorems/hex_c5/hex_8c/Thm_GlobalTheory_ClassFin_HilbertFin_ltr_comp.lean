-- Prove2me | Theorems.hex_c5.hex_8c.Thm_GlobalTheory_ClassFin_HilbertFin_ltr_comp
-- name    : GlobalTheory.ClassFin.HilbertFin.ltr_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:15:50.192359+00:00
-- url     : https://prove2.me/theorems/c58c61ea-e9b3-5e16-822c-68ece61c533a
-- title:
--   Hilbert Fin: ltr comp
-- statement:
--   The Hilbert Fin construction uses the ltr comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/HilbertFinitenessLeftInvariantMatrixPoly.lean#L47-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/HilbertFinitenessLeftInvariantMatrixPoly.lean#L47-L55

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_fa.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HilbertFinitenessLeftInvariantMatrixPoly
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
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.HilbertFin
open MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]

theorem GlobalTheory.ClassFin.HilbertFin.ltr_comp (g : Matrix ι ι ℂ) (f : MvPolynomial (ι × ι) ℂ) (n : ℕ) :
    ltr g (homogeneousComponent n f) = homogeneousComponent n (ltr g f) := by sorry
