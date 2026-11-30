-- Prove2me | Theorems.hex_5f.hex_cc.Thm_GlobalTheory_Core_Rk_finrank_ker_Pu_le_hsDev
-- name    : GlobalTheory.Core.Rk.finrank_ker_Pu_le_hsDev
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:21:21.822505+00:00
-- url     : https://prove2.me/theorems/5fcc3211-19a3-5ab8-8364-f5b8533226bb
-- title:
--   Rk: finrank ker Pu le hs Dev
-- statement:
--   The Rk construction uses the finrank ker Pu le hs Dev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FinrankKerPuLeHsDev.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FinrankKerPuLeHsDev.lean#L9-L16

import Mathlib
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerInclOn
import Definitions.hex_9b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinrankKerLeHilbertSchmidtNormSqSubIdStatement
import Definitions.hex_f1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinrankKerPuLeHsDev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S GlobalTheory.Core.Rk
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk

theorem GlobalTheory.Core.Rk.finrank_ker_Pu_le_hsDev (D : D7) (u : D.what₂.Word) :
    (Module.finrank ℂ (LinearMap.ker (D.s.Pu u : D.s.Cu u →ₗ[ℂ] D.s.HH)) : ℝ) ≤ hsDev D u := by sorry
