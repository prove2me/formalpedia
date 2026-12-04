-- Prove2me | Theorems.hex_ab.hex_e9.Thm_Formalism_L2_Rows_kaSmallOf_int
-- name    : Formalism.L2.Rows.kaSmallOf_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:13:56.749279+00:00
-- url     : https://prove2.me/theorems/abe9219f-bb2d-59ad-9456-7848a7c08a44
-- title:
--   Rows: ka Small Of int
-- statement:
--   The Rows construction uses the ka Small Of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/KaTiedIffKapDef.lean#L92-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/KaTiedIffKapDef.lean#L92-L100

import Definitions.hex_17.hex_45.Def_Formalism_LocalToGlobal_HilbertRowConditions_IsHilbertCF
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_03.hex_a2.Def_Formalism_LocalToGlobal_HilbertRowConditions_KaTiedIffKapDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Rows
open Formalism.BasicNotions Formalism.L2.Host

theorem Formalism.L2.Rows.kaSmallOf_int (D : D7) (j : ℕ) (τ : D.what₂.Tau) (c₀ : ℕ) : ∃ z : ℤ, kaSmallOf D j τ c₀ = z := by sorry
