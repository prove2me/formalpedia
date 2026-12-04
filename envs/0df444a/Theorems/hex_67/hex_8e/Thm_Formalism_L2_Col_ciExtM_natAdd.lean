-- Prove2me | Theorems.hex_67.hex_8e.Thm_Formalism_L2_Col_ciExtM_natAdd
-- name    : Formalism.L2.Col.ciExtM_natAdd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:22:43.842096+00:00
-- url     : https://prove2.me/theorems/678e204b-df6a-5652-9682-6883a1055405
-- title:
--   Col: ci Ext M nat Add
-- statement:
--   The Col construction uses the ci Ext M nat Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L631-L633
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L631-L633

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

theorem Formalism.L2.Col.ciExtM_natAdd {n c : ℕ} (A : Matrix (Fin n) (Fin n) E) (v : Fin (n + c) → E) (j : Fin c) :
    (ciExtM c A).mulVec v (Fin.natAdd n j) = v (Fin.natAdd n j) := by sorry
