-- Prove2me | Theorems.hex_cf.hex_f1.Thm_Formalism_L2_Col_twZrMap_coord
-- name    : Formalism.L2.Col.twZrMap_coord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:06:23.757637+00:00
-- url     : https://prove2.me/theorems/cff12f41-2d4b-5e84-a08f-ea1e5d77fbb9
-- title:
--   Col: tw Zr Map coord
-- statement:
--   The Col construction uses the tw Zr Map coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwZero.lean#L97-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwZero.lean#L97-L108

import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n c : ℕ}

theorem Formalism.L2.Col.twZrMap_coord (g : (Fin n → E) →ₗ[E] (Fin n → E)) (v : Fin (n + c) → E) (l : Fin (n + c)) :
    twZrMap g v l = if h : l.1 < n then g (twZrPr v) ⟨l.1, h⟩ else v l := by sorry
