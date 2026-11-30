-- Prove2me | Theorems.hex_67.hex_3b.Thm_GlobalTheory_ClassFin_ptsGroup_ev_adjugate
-- name    : GlobalTheory.ClassFin.ptsGroup_ev_adjugate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:32:37.855389+00:00
-- url     : https://prove2.me/theorems/673b1fbf-0978-417d-8531-84b56add4312
-- title:
--   Class Fin: pts Group ev adjugate
-- statement:
--   The Class Fin construction uses the pts Group ev adjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RatZariskiClosurePointsIsGroup.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RatZariskiClosurePointsIsGroup.lean#L26-L34

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_fa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AevalSumElimEqZeroOfMemPtsStatement
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatZariskiClosurePointsIsGroup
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
open GlobalTheory GlobalTheory.ClassFin
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ClassFin.ptsGroup_ev_adjugate {R : Type} [CommRing R] [Algebra ℚ R] (f : MvPolynomial (ι × ι) ℚ)
    (g : Matrix ι ι R) : ev (ev f (Matrix.mvPolynomialX ι ι ℚ).adjugate) g = ev f g.adjugate := by sorry
