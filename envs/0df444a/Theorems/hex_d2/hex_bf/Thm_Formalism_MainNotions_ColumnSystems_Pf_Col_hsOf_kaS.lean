-- Prove2me | Theorems.hex_d2.hex_bf.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_hsOf_kaS
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Col.hsOf_kaS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:22:54.16751+00:00
-- url     : https://prove2.me/theorems/d2bfa22a-d3e3-586f-8820-7b6c5e21822c
-- title:
--   Col: hs Of ka S
-- statement:
--   The Col construction uses the hs Of ka S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SymbolEq.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SymbolEq.lean#L21-L25

import Definitions.hex_b9.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NotCostlyZero
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_41.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SymbolEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.Col
variable {N K : ℕ} {vecc : Fin N → Bool} {B : Fin N → ℕ} {ka : Fin (N + 1) → Fin K → ℤ} {nu : ℕ → ℤ}

theorem Formalism.MainNotions.ColumnSystems.Pf.Col.hsOf_kaS (ka : Fin (N + 1) → Fin K → ℤ) (c : ℤ) (j : ℕ) : hsOf (kaS ka) c (j + 1) = hsOf ka c j := by sorry
