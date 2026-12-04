-- Prove2me | Theorems.hex_6d.hex_d4.Thm_Formalism_L2_Col_ob2rConj_one
-- name    : Formalism.L2.Col.ob2rConj_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:33:13.168515+00:00
-- url     : https://prove2.me/theorems/6dd48c36-5132-520f-9f50-8d5980f9d062
-- title:
--   Col: ob2r Conj one
-- statement:
--   The Col construction uses the ob2r Conj one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L121-L126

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.ob2rConj_one {n c : ℕ} (hq0 : (q : E) ≠ 0) : ob2rConj q n c (1 : Matrix (Fin (n + c)) (Fin (n + c)) E) = 1 := by sorry
