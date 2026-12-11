-- Prove2me | Theorems.hex_b1.hex_b0.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_sumIteLe
-- name    : Formalism.MainNotions.Proposition5Numerics.DdG.sumIteLe
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T05:50:04.181581+00:00
-- url     : https://prove2.me/theorems/b1b0c604-6b83-558d-8725-c623ce4202c5
-- title:
--   Dd G: sum Ite Le
-- statement:
--   The Dd G construction uses the sum Ite Le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L47-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L47-L57

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.Proposition5Numerics.DdG

theorem Formalism.MainNotions.Proposition5Numerics.DdG.sumIteLe {α β : Type} [Fintype α] (g : α → β) (h : α → ℕ) (b : β) (t0 : α)
    (hu : ∀ t, g t = b → t = t0) : (∑ t, if g t = b then h t else 0) ≤ h t0 := by sorry
