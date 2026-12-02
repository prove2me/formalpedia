-- Prove2me | Theorems.hex_6f.hex_0f.Thm_GlobalTheory_Dict_TieModel_exists_levTie
-- name    : GlobalTheory.Dict.TieModel.exists_levTie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:27:53.550773+00:00
-- url     : https://prove2.me/theorems/6f0fbd7e-279e-5560-b37b-7dcad03578be
-- title:
--   Tie Model: exists lev Tie
-- statement:
--   The Tie Model construction uses the exists lev Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SpanningFamilies/CoeffCongFactor.lean#L344-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SpanningFamilies/CoeffCongFactor.lean#L344-L382

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_2b.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_CoeffCongFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open GlobalTheory.SW.Lev
open Formalism.L2.Pj
open scoped Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.TieModel
noncomputable section
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E] {r n : ℕ} {X : Data E r}
variable {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.Dict.TieModel.exists_levTie (d : DeltaDat Xo c n) (σ : c.F →+* ℂ) (hI : d.l₂.Mb = l.Mb * d.I)
    (hc : IsCoprime (Mfr l) (Jd d)) (X : Data E (Dw.p + Dw.q)) (hn : Dw.p + Dw.q ≤ n) :
    ∃ D : SW.Level X, LevTie d σ (spanInd d) D hn := by sorry
