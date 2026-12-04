-- Prove2me | Theorems.hex_d6.hex_4d.Thm_Formalism_L2_Col_ciExtM_castAdd
-- name    : Formalism.L2.Col.ciExtM_castAdd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:21:10.691627+00:00
-- url     : https://prove2.me/theorems/d64dbbaf-75a1-5d26-865c-e47ce8573a13
-- title:
--   Col: ci Ext M cast Add
-- statement:
--   The Col construction uses the ci Ext M cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L627-L629
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L627-L629

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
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

theorem Formalism.L2.Col.ciExtM_castAdd {n c : ℕ} (A : Matrix (Fin n) (Fin n) E) (v : Fin (n + c) → E) (l : Fin n) :
    (ciExtM c A).mulVec v (Fin.castAdd c l) = ∑ l' : Fin n, A l l' * v (Fin.castAdd c l') := by sorry
