-- Prove2me | Theorems.hex_83.hex_ff.Thm_GlobalTheory_Core_Rk_psiInt_iff
-- name    : GlobalTheory.Core.Rk.psiInt_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:20:45.074835+00:00
-- url     : https://prove2.me/theorems/83ff22d2-3a51-5964-9717-5e887a43fb46
-- title:
--   Rk: psi Int iff
-- statement:
--   The Rk construction uses the psi Int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HtPsiLeIffExists.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HtPsiLeIffExists.lean#L54-L59

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_a3.hex_66.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions
variable (D : D7) (u : D.what₂.Word)

theorem GlobalTheory.Core.Rk.psiInt_iff (N : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) :
    PsiInt D u N ↔ PsiRat D u ∧ ∀ x ∈ N, ∃ y ∈ (Pt D u).L,
      (D.fm u).ptEmb y = PsiC (D.mem u).C (D.mem u).A (D.mem u).P (D.eMu u (D.jN u x)) := by sorry
