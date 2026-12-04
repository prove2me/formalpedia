-- Prove2me | Theorems.hex_7b.hex_fe.Thm_Formalism_L2_Col_owedC_chr_intCast
-- name    : Formalism.L2.Col.owedC_chr_intCast
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:14:17.183339+00:00
-- url     : https://prove2.me/theorems/7bfe4b1c-28ba-51ec-8e45-8a97183d4ff2
-- title:
--   Col: owed C chr int Cast
-- statement:
--   The Col construction uses the owed C chr int Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedC.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedC.lean#L53-L57

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable {A : Type} [CommRing A] [Finite A] {p : ℕ}
variable {K : Type} [Field K]

theorem Formalism.L2.Col.owedC_chr_intCast (hp : p.Prime) (h : Nat.card A = p) {ζ : K} (hζ : ζ ^ p = 1) (a : ℤ) :
    owedC_chr hp h hζ (a : A) = ζ ^ a := by sorry
