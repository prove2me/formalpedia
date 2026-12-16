-- Prove2me | Theorems.hex_8c.hex_e5.Thm_ChoiSandwich_idTensorSuperop_pureDensity
-- name    : ChoiSandwich.idTensorSuperop_pureDensity
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T04:37:57.738497+00:00
-- url     : https://prove2.me/theorems/8ce53f80-cbc6-52cc-ba4d-e4db48ac351e
-- title:
--   A Kraus map on a pure input is a congruence of the Choi matrix
-- statement:
--   Let $K=(K_j)_{j<m}$ be Kraus operators from a register $I$ to a register $O$, acting as
--   $\mathcal{E}(\rho)=\sum_j K_j\rho K_j^{\dagger}$, and let $\psi\in\mathbb{C}^{I\times I}$ be any
--   vector on a doubled register (not necessarily normalized). Write $R$ for $\psi$ reshaped into an
--   $I\times I$ matrix, $R_{r,i}=\psi(r,i)$, and let $J(\mathcal{E})$ be the unnormalized Choi matrix.
--
--   Then applying $\mathrm{id}\otimes\mathcal{E}$ to the rank-one matrix $|\psi\rangle\langle\psi|$ is a
--   congruence of the Choi matrix:
--   $$ (\mathrm{id}\otimes\mathcal{E})\bigl(|\psi\rangle\langle\psi|\bigr)
--      \;=\; (R\otimes 1)\,J(\mathcal{E})\,(R\otimes 1)^{\dagger}. $$
-- source:
--   Extracted from the proof of QAlgorithms.Papers.Independent.Intake100.P57.choi_diamond_bound. Stated for an arbitrary, unnormalized input vector so that it applies to the columns of a matrix square root.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.hex_b7.hex_81.Def_QAlgorithms_Papers_Independent_Information100_P34

set_option autoImplicit false

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P34 (choi)
open scoped Matrix ComplexConjugate Kronecker ComplexOrder MatrixOrder NNReal

noncomputable section

namespace ChoiSandwich

/-- The action of a Kraus map on a (possibly unnormalized) pure input, extended by a
reference register, is a congruence of the Choi matrix. -/
theorem idTensorSuperop_pureDensity {I O : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] {m : ℕ} (K : Fin m → Matrix O I ℂ) (psi : I × I → ℂ) :
    idTensorSuperop (R := I) (krausApply K) (Matrix.of fun p q => psi p * conj (psi q))
      = ((Matrix.of fun r i => psi (r, i) : Matrix I I ℂ) ⊗ₖ (1 : Matrix O O ℂ))
          * choi (krausApply K)
          * ((Matrix.of fun r i => psi (r, i) : Matrix I I ℂ) ⊗ₖ (1 : Matrix O O ℂ))ᴴ := by
  sorry

end ChoiSandwich
