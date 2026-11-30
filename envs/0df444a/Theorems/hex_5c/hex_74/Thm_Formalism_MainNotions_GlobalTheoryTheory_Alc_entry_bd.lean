-- Prove2me | Theorems.hex_5c.hex_74.Thm_Formalism_MainNotions_GlobalTheoryTheory_Alc_entry_bd
-- name    : Formalism.MainNotions.GlobalTheoryTheory.Alc.entry_bd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:01:00.015293+00:00
-- url     : https://prove2.me/theorems/5c748253-33d1-5c21-a284-f21317d2fb62
-- title:
--   Alc: entry bd
-- statement:
--   The Alc construction uses the entry bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/AlcoveOf.lean#L65-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/AlcoveOf.lean#L65-L121

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_95.hex_84.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLb
import Definitions.hex_db.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlcoveOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.GlobalTheoryTheory.Alc
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.GlobalTheoryTheory.Alc.entry_bd {D : D7} {L : SizeData₂ D} {Cn cL : ℝ} (hcL : 1 ≤ cL) (hN : J.NumsL D L Cn cL) (hW : J.WtsL D L Cn)
    (u : D.what₂.Word) (τ : D.what₂.Tau) (i : ℕ) (hi : i ≤ D.R.m) (a : Fin (D.R.N i)) :
    -(2 * L.sc.b + L.sc.b') ≤ ((((D.fm u).lam i τ).w a : ℤ) : ℝ) ∧
      ((((D.fm u).lam i τ).w a : ℤ) : ℝ) ≤ 2 * (L.sc.x * L.sc.b) + L.sc.b' * L.sc.b' / 64 := by sorry
