-- Prove2me | Theorems.hex_91.hex_4f.Thm_Formalism_L2_Col_mem_of_smul_mem_of_add_eq_one
-- name    : Formalism.L2.Col.mem_of_smul_mem_of_add_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:56:58.83656+00:00
-- url     : https://prove2.me/theorems/914fd5a7-0588-558b-bbbe-b8c92b63c625
-- title:
--   Col: mem of smul mem of add eq one
-- statement:
--   The Col construction uses the mem of smul mem of add eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MemOfSmulMemOfAddEqOne.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MemOfSmulMemOfAddEqOne.lean#L36-L40

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module

theorem Formalism.L2.Col.mem_of_smul_mem_of_add_eq_one {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {A : Submodule R V} {x : V} {a b : R}
    (hab : a + b = 1) (ha : a • x ∈ A) (hb : b • x ∈ A) : x ∈ A := by sorry
