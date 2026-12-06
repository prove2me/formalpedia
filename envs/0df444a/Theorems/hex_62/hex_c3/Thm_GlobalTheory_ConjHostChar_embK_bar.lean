-- Prove2me | Theorems.hex_62.hex_c3.Thm_GlobalTheory_ConjHostChar_embK_bar
-- name    : GlobalTheory.ConjHostChar.embK_bar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:56:10.968305+00:00
-- url     : https://prove2.me/theorems/62c3bbb1-0e4a-59bd-8b23-9854c4905a23
-- title:
--   Conj Host Char: emb K bar
-- statement:
--   The Conj Host Char construction uses the emb K bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HostIntegerCharacterCompConjEqConjEmbedding.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HostIntegerCharacterCompConjEqConjEmbedding.lean#L8-L14

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_6c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostIntegerCharacterCompConjEqConjEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjHostChar

theorem GlobalTheory.ConjHostChar.embK_bar {E : Type} [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E)
    {l : Level H} (c : Coeff l) (τ : E →+* ℂ) (a : 𝓞 E) :
    embK c τ (H.bar a) = embK c (conjEmb τ) a := by sorry
