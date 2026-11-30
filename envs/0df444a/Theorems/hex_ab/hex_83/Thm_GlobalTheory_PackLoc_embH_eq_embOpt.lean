-- Prove2me | Theorems.hex_ab.hex_83.Thm_GlobalTheory_PackLoc_embH_eq_embOpt
-- name    : GlobalTheory.PackLoc.embH_eq_embOpt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:51:30.292541+00:00
-- url     : https://prove2.me/theorems/ab835222-f3fb-5a82-8260-761efdd7a133
-- title:
--   Pack Loc: emb H eq emb Opt
-- statement:
--   The Pack Loc construction uses the emb H eq emb Opt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EmbLEqEmbOptL.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EmbLEqEmbOptL.lean#L19-L20

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_c2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbLEqEmbOptL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PackLoc

theorem GlobalTheory.PackLoc.embH_eq_embOpt {n : ℕ} (e : Option (Fin n) ≃ Fin (n + 1)) (h : Matrix (Fin n) (Fin n) ℂ) :
    GlobalTheory.SepReal.embH e h = embOpt e h := by sorry
