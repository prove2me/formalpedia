-- Prove2me | Theorems.hex_b0.hex_a3.Thm_Formalism_L2_Col_ocbPhi_ranks
-- name    : Formalism.L2.Col.ocbPhi_ranks
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:35:03.2836+00:00
-- url     : https://prove2.me/theorems/b0a38748-3069-5e43-a46c-1c901684fb88
-- title:
--   Col: ocb Phi ranks
-- statement:
--   The Col construction uses the ocb Phi ranks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/OcbPhiFIdxFPos.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/OcbPhiFIdxFPos.lean#L32-L36

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_0a.hex_77.Def_Formalism_LocalToGlobal_Columns_OcbPhiFIdxFPos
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

theorem Formalism.L2.Col.ocbPhi_ranks {k₀ m t j n' c n : ℕ} (hr : ocbRanks k₀ m t j n' c n) :
    k₀ ≤ n' ∧ k₀ ≤ n ∧ k₀ + m - 1 + (j - 1) * t ≤ n + c ∧ k₀ + m - 1 + (j - 1) * t = n' + (c + 1) ∧ 1 ≤ k₀ ∧ 4 ≤ m := by sorry
