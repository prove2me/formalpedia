-- Prove2me | Theorems.hex_a4.hex_6f.Thm_Formalism_L2_Col_smul_mem_ideal_smul_comm
-- name    : Formalism.L2.Col.smul_mem_ideal_smul_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:31:48.748145+00:00
-- url     : https://prove2.me/theorems/a46fea5f-44ab-57f0-8013-8f5772c05d92
-- title:
--   Col: smul mem ideal smul comm
-- statement:
--   The Col construction uses the smul mem ideal smul comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MemOfSmulMemOfAddEqOne.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MemOfSmulMemOfAddEqOne.lean#L76-L82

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem Formalism.L2.Col.smul_mem_ideal_smul_comm {I J : Ideal (𝓞 E)} {X : Submodule (𝓞 E) (Sp E n)} {r : 𝓞 E} (hr : r ∈ J) {q : Sp E n}
    (hq : q ∈ I • X) : r • q ∈ I • (J • X) := by sorry
