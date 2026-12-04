-- Prove2me | Theorems.hex_4c.hex_8d.Thm_Formalism_L2_Col_second_level_reduction_group
-- name    : Formalism.L2.Col.second_level_reduction_group
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:22:32.470479+00:00
-- url     : https://prove2.me/theorems/4c8d1aa2-23e6-5366-b81a-3c0ecf07f5d7
-- title:
--   Col: second level reduction group
-- statement:
--   The Col construction uses the second level reduction group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L971-L993
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L971-L993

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
variable {X : Fields} {Pr : Primes X} (Ch : Chars X Pr Examples₂.R0.m)

theorem Formalism.L2.Col.second_level_reduction_group (hX : X.Ok) (hPr : Pr.Ok) (w : Pr.vGs) (hbar : GL (Fin (Examples₂.R0.N 1)) (𝓞 X.E ⧸ w.1.asIdeal)) :
    hbar ∈ (colLev Ch 1 w).H ↔ ∃ g ∈ prCat (Pr := Pr) (R := Examples₂.R0) false 1 w.1 1,
      ∀ x ∈ stdAt X.E (Examples₂.R0.N 1) w.1, redV w.1 (g x) = hbar.1.mulVec (redV w.1 x) := by sorry
