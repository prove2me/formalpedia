-- Prove2me | Theorems.hex_ce.hex_3c.Thm_Formalism_L2_Col_ob2rMat_mul
-- name    : Formalism.L2.Col.ob2rMat_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:28:49.319559+00:00
-- url     : https://prove2.me/theorems/ce3cc6a9-4924-5470-bfe8-ca614b1118bf
-- title:
--   Col: ob2r Mat mul
-- statement:
--   The Col construction uses the ob2r Mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L35-L39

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

theorem Formalism.L2.Col.ob2rMat_mul {N : ℕ} (φ ψ : (Fin N → k) ≃ₗ[k] (Fin N → k)) : ob2rMat (φ * ψ) = ob2rMat φ * ob2rMat ψ := by sorry
