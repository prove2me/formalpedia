-- Prove2me | Theorems.hex_b0.hex_9e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_inner_e
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.inner_e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T10:34:52.864054+00:00
-- url     : https://prove2.me/theorems/b09eb0ea-ad81-4c5a-8f94-f942eebe47af
-- title:
--   LT: inner e
-- statement:
--   The LT construction uses the inner e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTLat.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTLat.lean#L74-L77

import Definitions.hex_7f.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTEmb
import Definitions.hex_f9.hex_b5.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTNorm
import Definitions.hex_4d.hex_95.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTGeo
import Definitions.hex_c5.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Module
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.inner_e {S : HSpace E} (hσ : ∀ (φ : E →+* ℂ) a, φ (star a) = star (φ a)) (M : Model S)
    (L : Submodule (𝓞 E) S.V) {ι : Type} [Fintype ι] (e : Basis ι ℤ L) (i j : ι) :
    ⟪psi M (e i : S.V), psi M (e j : S.V)⟫_ℝ = (GQ S L e i j : ℝ) := by sorry
