-- Prove2me | Theorems.hex_d1.hex_24.Thm_Formalism_L2_Col_owedC_exp_zpow
-- name    : Formalism.L2.Col.owedC_exp_zpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:15:56.203432+00:00
-- url     : https://prove2.me/theorems/d124c627-f10c-5086-86fc-9be20d2a3406
-- title:
--   Col: owed C exp zpow
-- statement:
--   The Col construction uses the owed C exp zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedC.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedC.lean#L91-L95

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
variable {X : Fields} {Pr : Primes X}

theorem Formalism.L2.Col.owedC_exp_zpow (n : ℕ) (b : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I / n) ^ b = Complex.exp (2 * Real.pi * Complex.I * b / n) := by sorry
