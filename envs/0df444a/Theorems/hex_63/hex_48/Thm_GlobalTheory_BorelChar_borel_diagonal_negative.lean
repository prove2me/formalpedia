-- Prove2me | Theorems.hex_63.hex_48.Thm_GlobalTheory_BorelChar_borel_diagonal_negative
-- name    : GlobalTheory.BorelChar.borel_diagonal_negative
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:56:08.488085+00:00
-- url     : https://prove2.me/theorems/63484822-bbd3-5609-82e8-b4f525a6059a
-- title:
--   Borel Char: borel diagonal negative
-- statement:
--   The Borel Char construction uses the borel diagonal negative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ProdSplitConjugateEmbeddings.lean#L79-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ProdSplitConjugateEmbeddings.lean#L79-L91

import Mathlib
import Definitions.hex_49.hex_54.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameEx
import Definitions.hex_56.hex_96.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameExBor
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_e9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NormDiagEqNormBdiag
import Definitions.hex_3b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ProdSplitConjugateEmbeddings
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.BorelChar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {l : Level H} {r : ℕ}

theorem GlobalTheory.BorelChar.borel_diagonal_negative (X : Data E r) (b : Frame X.Ψ r) (τ' : E →+* ℂ) (h : τ' ∈ X.Ψ) (i : ℕ)
    (hi : X.p0 - 1 - i < r) :
    bdiag X b (conjEmb τ') i = (b ⟨τ', h⟩ ⟨X.p0 - 1 - i, hi⟩ ⟨X.p0 - 1 - i, hi⟩)⁻¹ := by sorry
