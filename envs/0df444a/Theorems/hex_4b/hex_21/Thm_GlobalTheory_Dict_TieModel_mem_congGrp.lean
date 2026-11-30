-- Prove2me | Theorems.hex_4b.hex_21.Thm_GlobalTheory_Dict_TieModel_mem_congGrp
-- name    : GlobalTheory.Dict.TieModel.mem_congGrp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:53:13.054233+00:00
-- url     : https://prove2.me/theorems/4b21bb04-9f62-59af-83cc-8c855a84b833
-- title:
--   Tie Model: mem cong Grp
-- statement:
--   The Tie Model construction uses the mem cong Grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SpanningFamilies/CoeffCongFactor.lean#L277-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SpanningFamilies/CoeffCongFactor.lean#L277-L290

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
omit [NumberField E] [IsCMField E]

theorem GlobalTheory.Dict.TieModel.mem_congGrp {𝔪 𝔞 : Ideal (𝓞 E)} (h : 𝔪 ≤ 𝔞) (k : GL (Fin r) (𝓞 E ⧸ 𝔪)) :
    k ∈ congGrp r h ↔ ∀ i j, ∃ a ∈ 𝔞,
      (k : Matrix (Fin r) (Fin r) (𝓞 E ⧸ 𝔪)) i j - (1 : Matrix (Fin r) (Fin r) (𝓞 E ⧸ 𝔪)) i j =
        Ideal.Quotient.mk 𝔪 a := by sorry
