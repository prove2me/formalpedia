-- Prove2me | Theorems.hex_b6.hex_4a.Thm_GlobalTheory_BorelChar_bchar_laU_eq
-- name    : GlobalTheory.BorelChar.bchar_laU_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:02:47.271748+00:00
-- url     : https://prove2.me/theorems/b64a50a4-a704-5227-a6e3-536941ff53f2
-- title:
--   Borel Char: bchar la U eq
-- statement:
--   The Borel Char construction uses the bchar la U eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ProdSplitConjugateEmbeddings.lean#L95-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ProdSplitConjugateEmbeddings.lean#L95-L204

import Mathlib
import Definitions.hex_49.hex_54.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameEx
import Definitions.hex_56.hex_96.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameExBor
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_e9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NormDiagEqNormBdiag
import Definitions.hex_3b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ProdSplitConjugateEmbeddings
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
variable {Dw : Datum H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ}

theorem GlobalTheory.BorelChar.bchar_laU_eq (U : Unf Xo c σ r) (hσ : GoodEmb c σ) (hU : IsUnf U) (k : U.Comp)
    (b : Frame (U.X k).Ψ r) (hb : b ∈ Bor (U.X k).Ψ r) (a : (E →+* ℂ) × ℕ → ℕ) (n m : ℕ) (hm : n = m + m) :
    bchar (laU U a n k) b = bdet (U.X k) b ^ m *
      ∏ τ : E →+* ℂ, ∏ i : Fin (Dw.mult τ), bdiag (U.X k) b (relab c σ τ) i ^ a (τ, i) := by sorry
