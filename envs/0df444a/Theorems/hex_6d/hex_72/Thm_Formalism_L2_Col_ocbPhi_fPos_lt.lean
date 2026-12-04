-- Prove2me | Theorems.hex_6d.hex_72.Thm_Formalism_L2_Col_ocbPhi_fPos_lt
-- name    : Formalism.L2.Col.ocbPhi_fPos_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:35:14.583089+00:00
-- url     : https://prove2.me/theorems/6d7232e3-c3a2-5b52-bc31-8f94be219c6d
-- title:
--   Col: ocb Phi f Pos lt
-- statement:
--   The Col construction uses the ocb Phi f Pos lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/OcbPhiFIdxFPos.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/OcbPhiFIdxFPos.lean#L24-L26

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

theorem Formalism.L2.Col.ocbPhi_fPos_lt {k₀ c n l : ℕ} (_hk : k₀ ≤ n) (hl : l < n + c) : LocE.fPos k₀ c n l < n + c := by sorry
