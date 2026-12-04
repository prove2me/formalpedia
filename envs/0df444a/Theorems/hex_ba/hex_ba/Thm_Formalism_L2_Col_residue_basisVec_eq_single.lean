-- Prove2me | Theorems.hex_ba.hex_ba.Thm_Formalism_L2_Col_residue_basisVec_eq_single
-- name    : Formalism.L2.Col.residue_basisVec_eq_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:31:42.744469+00:00
-- url     : https://prove2.me/theorems/baba2593-a4fd-5052-bb0d-8bce15df6f2d
-- title:
--   Col: residue basis Vec eq single
-- statement:
--   The Col construction uses the residue basis Vec eq single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L15-L21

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

theorem Formalism.L2.Col.residue_basisVec_eq_single {N i : ℕ} (hi : i < N) : Loc.eN k N i = Pi.single (⟨i, hi⟩ : Fin N) (1 : k) := by sorry
