-- Prove2me | Theorems.hex_d6.hex_3a.Thm_Formalism_L2_Col_residueR1_matrix_blockTriangular
-- name    : Formalism.L2.Col.residueR1_matrix_blockTriangular
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:29:23.261022+00:00
-- url     : https://prove2.me/theorems/d63a99eb-04c8-505d-8e5d-1f942b0b4769
-- title:
--   Col: residue R1 matrix block Triangular
-- statement:
--   The Col construction uses the residue R1 matrix block Triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L63-L68

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {k : Type} [CommRing k]

theorem Formalism.L2.Col.residueR1_matrix_blockTriangular {n c : ℕ} {ρ : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)} (hρ : Loc.R1cond k n c ρ) :
    (ob2rMat ρ).BlockTriangular (ob2rGam n) := by sorry
