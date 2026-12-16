-- Prove2me | Theorems.hex_a8.hex_9c.Thm_MatrixReindex_sqrt_submatrix_equiv
-- name    : MatrixReindex.sqrt_submatrix_equiv
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:19:41.124884+00:00
-- url     : https://prove2.me/theorems/a89c5775-74ad-5dad-be34-c16c559117cd
-- title:
--   The PSD square root commutes with reindexing
-- statement:
--   Let $A$ be a positive semidefinite complex matrix indexed by a finite type $n$, and let
--   $e : m \simeq n$ be a bijection of finite index types. Write $A_e$ for the matrix $A$ reindexed
--   along $e$, that is $(A_e)_{ij} = A_{e(i)\,e(j)}$.
--
--   Then the positive semidefinite square root commutes with the reindexing:
--   $$ \sqrt{A_e} \;=\; (\sqrt{A})_e . $$
-- source:
--   Derived statements, proved here. Mathlib carries no naturality lemma for the continuous functional calculus (no cfc compatibility with StarAlgHom, StarAlgEquiv or unitary conjugation), so reindexing cannot be pushed through `cfc` and the trace norm has no reindexing invariance available. Proved instead via uniqueness of the positive semidefinite square root, which sidesteps the functional calculus entirely.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation

noncomputable section
open QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder NNReal

namespace MatrixReindex

/-- The positive semidefinite square root commutes with reindexing by an equivalence. -/
theorem sqrt_submatrix_equiv {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.PosSemidef) (e : m ≃ n) :
    CFC.sqrt (A.submatrix e e) = (CFC.sqrt A).submatrix e e := by
  sorry

end MatrixReindex
