-- Prove2me | Theorems.hex_83.hex_0c.Thm_Formalism_L2_Col_owedC_exists_exp
-- name    : Formalism.L2.Col.owedC_exists_exp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:14:19.082688+00:00
-- url     : https://prove2.me/theorems/830c86ff-fac2-58be-b540-cc7286598ae8
-- title:
--   Col: owed C exists exp
-- statement:
--   The Col construction uses the owed C exists exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedC.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedC.lean#L121-L126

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

theorem Formalism.L2.Col.owedC_exists_exp {K : Type} [Field K] (σ₀ : K →+* ℂ) {n : ℕ} (hn : n ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    ∃ ζ' : K, σ₀ ζ' = Complex.exp (2 * Real.pi * Complex.I / n) := by sorry
