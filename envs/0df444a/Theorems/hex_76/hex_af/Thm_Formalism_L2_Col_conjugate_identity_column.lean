-- Prove2me | Theorems.hex_76.hex_af.Thm_Formalism_L2_Col_conjugate_identity_column
-- name    : Formalism.L2.Col.conjugate_identity_column
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:32:57.447412+00:00
-- url     : https://prove2.me/theorems/76afdb9b-1564-57fd-927e-bff383da87b4
-- title:
--   Col: conjugate identity column
-- statement:
--   The Col construction uses the conjugate identity column property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L151-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L151-L160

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

theorem Formalism.L2.Col.conjugate_identity_column {n c : ℕ} (hq0 : (q : E) ≠ 0) {L : Matrix (Fin (n + c)) (Fin (n + c)) E} {R : Matrix (Fin (n + c)) (Fin (n + c)) (𝓞 E ⧸ P.asIdeal)}
    (hL0 : ∀ l s, R l s = 0 → L l s = 0) (hL1 : ∀ l s, R l s = 1 → L l s = 1) {l s : Fin (n + c)}
    (h : R l s = if l.1 = s.1 then 1 else 0) : ob2rConj q n c L l s = if l.1 = s.1 then 1 else 0 := by sorry
