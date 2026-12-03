-- Prove2me | Theorems.hex_d3.hex_f8.Thm_Formalism_L2_Col_mem_dualFr
-- name    : Formalism.L2.Col.mem_dualFr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T06:51:09.413634+00:00
-- url     : https://prove2.me/theorems/d3f80475-2812-58d8-97f7-ec64f5e04210
-- title:
--   Col: mem dual Fr
-- statement:
--   The Col construction uses the mem dual Fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefColLemmas.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefColLemmas.lean#L85-L86

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem Formalism.L2.Col.mem_dualFr (M : Submodule (𝓞 K) (Fin n → K)) (φ : Fin n → K) :
    φ ∈ dualFr M ↔ ∀ x ∈ M, φ ⬝ᵥ x ∈ (1 : Submodule (𝓞 K) K) := by sorry
