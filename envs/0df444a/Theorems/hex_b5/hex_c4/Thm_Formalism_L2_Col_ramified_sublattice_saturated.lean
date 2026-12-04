-- Prove2me | Theorems.hex_b5.hex_c4.Thm_Formalism_L2_Col_ramified_sublattice_saturated
-- name    : Formalism.L2.Col.ramified_sublattice_saturated
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:25:31.82619+00:00
-- url     : https://prove2.me/theorems/b5c44037-ba04-5e0a-9097-81c97e57d769
-- title:
--   Col: ramified sublattice saturated
-- statement:
--   The Col construction uses the ramified sublattice saturated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTLemmas.lean#L364-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTLemmas.lean#L364-L373

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)

theorem Formalism.L2.Col.ramified_sublattice_saturated (u : Pr.Word) {a : 𝓞 X.K} (ha : a ≠ 0) {φ : MfV W Ch u} (hφ : φ ∈ MfL W Ch u)
    (h : a • φ ∈ ramifiedSublattice W Ch u) : φ ∈ ramifiedSublattice W Ch u := by sorry
