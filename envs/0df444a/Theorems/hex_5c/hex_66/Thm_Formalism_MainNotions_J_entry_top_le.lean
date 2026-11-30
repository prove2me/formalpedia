-- Prove2me | Theorems.hex_5c.hex_66.Thm_Formalism_MainNotions_J_entry_top_le
-- name    : Formalism.MainNotions.J.entry_top_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:07:44.600578+00:00
-- url     : https://prove2.me/theorems/5c6623f6-f3f4-50b2-9175-bf383eeea824
-- title:
--   J: entry top le
-- statement:
--   The J construction uses the entry top le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLo.lean#L70-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLo.lean#L70-L100

import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_db.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlcoveOf
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions

theorem Formalism.MainNotions.J.entry_top_le {D : D7} {L : SizeData₂ D} {Cn cL : ℝ} (hcL : 1 ≤ cL) (hN : NumsL D L Cn cL) (hW : WtsL D L Cn)
    (u : D.what₂.Word) (τ : D.what₂.Tau) (hτ : τ ∈ topsOf D.host D.eTau) (i : ℕ) (hi' : i ≤ D.R.m) (a : Fin (D.R.N i))
    (ha0 : a.1 ≠ 0) : |((((D.fm u).lam i τ).w a : ℤ) : ℝ)| ≤ 2 * L.sc.b' := by sorry
