-- Prove2me | Theorems.hex_be.hex_21.Thm_GlobalTheory_RegSch_Inhab_cols_mul_rows
-- name    : GlobalTheory.RegSch.Inhab.cols_mul_rows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:13:57.61923+00:00
-- url     : https://prove2.me/theorems/be21ccf6-f238-5604-a76c-e04052c2ce67
-- title:
--   Inhab: cols mul rows
-- statement:
--   The Inhab construction uses the cols mul rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L43-L48

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}
open Matrix Formalism.UG
variable {A B : Type} [CommRing A] [CommRing B] (σ : A →+* A) {n m k : Type}
variable [Fintype n] [Fintype m] [Fintype k] [DecidableEq n] [DecidableEq m] [DecidableEq k]

theorem GlobalTheory.RegSch.Inhab.cols_mul_rows {s u : A} (h : 2 * (s * u) = 1) {x y : Matrix n k A} {z : Matrix n m A} {p q : Matrix k n A}
    {r : Matrix m n A} (h1 : x ⬝ p + z ⬝ r + y ⬝ q = 1) (e : n ≃ (k ⊕ m) ⊕ k) :
    (frameCols s x y z).submatrix id e ⬝ (frameRows u p q r).submatrix e id = 1 := by sorry
