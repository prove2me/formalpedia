-- Prove2me | Theorems.hex_d9.hex_c2.Thm_GlobalTheory_PetAdd_IsGram_add_le
-- name    : GlobalTheory.PetAdd.IsGram.add_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:03:44.726626+00:00
-- url     : https://prove2.me/theorems/d9c22259-71b1-53e6-a257-541054f3795a
-- title:
--   Is Gram: add le
-- statement:
--   The Is Gram construction uses the add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeterssonNormComponentAddLeOfGramFrame.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeterssonNormComponentAddLeOfGramFrame.lean#L17-L26

import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_3b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeterssonNormComponentAddLeOfGramFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.AllWt
open GlobalTheory GlobalTheory.PetAdd

theorem GlobalTheory.PetAdd.IsGram.add_le {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
    {ι : Type} [Fintype ι] [DecidableEq ι] {b : Module.Basis ι K V} {X : InfinitePlace K → Matrix ι ι ℂ}
    {N : (K →+* ℂ) → V → ℝ} (h : IsGram b X N) (v : InfinitePlace K) (f g : V) :
    N v.embedding (f + g) ≤ N v.embedding f + N v.embedding g := by sorry
