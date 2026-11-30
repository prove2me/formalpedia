-- Prove2me | Theorems.hex_73.hex_b9.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_dot_reindex
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.dot_reindex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:03:14.34041+00:00
-- url     : https://prove2.me/theorems/73b95061-e665-59f0-9aab-ae313f6e726b
-- title:
--   Trace Integrality: dot reindex
-- statement:
--   The Trace Integrality construction uses the dot reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean#L103-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean#L103-L111

import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Matrix
open Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.dot_reindex {m ι : Type} [Fintype m] [Fintype ι] (e : m ≃ ι) (G : Matrix m m ℂ) (a b : m → ℂ) :
    star (a ∘ e.symm) ⬝ᵥ (G.reindex e e) *ᵥ (b ∘ e.symm) = star a ⬝ᵥ G *ᵥ b := by sorry
