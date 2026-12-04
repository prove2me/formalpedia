-- Prove2me | Theorems.hex_68.hex_ca.Thm_Formalism_L2_Col_ob2rConj_zero
-- name    : Formalism.L2.Col.ob2rConj_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:28:59.000874+00:00
-- url     : https://prove2.me/theorems/68cad81e-0e2f-53ab-a1a1-8dd45e14a3bb
-- title:
--   Col: ob2r Conj zero
-- statement:
--   The Col construction uses the ob2r Conj zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L128-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L128-L129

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

theorem Formalism.L2.Col.ob2rConj_zero {n c : ℕ} {L : Matrix (Fin (n + c)) (Fin (n + c)) E} {l s : Fin (n + c)} (h : L l s = 0) : ob2rConj q n c L l s = 0 := by sorry
