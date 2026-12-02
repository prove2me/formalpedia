-- Prove2me | Theorems.hex_7f.hex_cc.Thm_GlobalTheory_Dict_TieModel_red_iff
-- name    : GlobalTheory.Dict.TieModel.red_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:53:13.528197+00:00
-- url     : https://prove2.me/theorems/7fcc2a8e-c06b-574a-bc01-b753659fecad
-- title:
--   Tie Model: red iff
-- statement:
--   The Tie Model construction uses the red iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SpanningFamilies/CoeffCongFactor.lean#L160-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SpanningFamilies/CoeffCongFactor.lean#L160-L246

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

theorem GlobalTheory.Dict.TieModel.red_iff (D : SW.Level X) {𝔞 𝔟 : Ideal (𝓞 E)} (hm : D.𝔪 = 𝔞 * 𝔟) (hc : IsCoprime 𝔞 𝔟)
    {L : Lt E r} (hL : L ∈ D.lats) {y z : Fin r → Fin r → E} (hz : ∀ i, z i ∈ L)
    (h1 : ∀ i, Cong X 𝔟 (y i) (z i)) (h2 : ∀ i, Cong X 𝔞 (y i) (D.β i)) :
    (∃ k : GL (Fin r) (𝓞 E ⧸ D.𝔪), (∀ i j, ∃ a ∈ 𝔞,
      (k : Matrix (Fin r) (Fin r) (𝓞 E ⧸ D.𝔪)) i j - (1 : Matrix (Fin r) (Fin r) (𝓞 E ⧸ D.𝔪)) i j =
        Ideal.Quotient.mk D.𝔪 a) ∧ D.Red y k) ↔
    L ≤ loc 𝔟 (Submodule.span (𝓞 E) (Set.range z) ⊔ 𝔟 • L) := by sorry
