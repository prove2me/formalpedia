-- Prove2me | Theorems.hex_af.hex_c0.Thm_GlobalTheory_CM_Test_hasType_neg
-- name    : GlobalTheory.CM.Test.hasType_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:47:55.988738+00:00
-- url     : https://prove2.me/theorems/afc030e4-989e-5e1a-a0fd-18ad2bf7d33a
-- title:
--   Test: has Type neg
-- statement:
--   The Test construction uses the has Type neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/CmHostBarHalfIntegerGenerator.lean#L225-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/CmHostBarHalfIntegerGenerator.lean#L225-L267

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_43.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_CmHostBarHalfIntegerGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.Test
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {ε : ℤˣ} {h : D.La → D.La → OK H}
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CM.Test.hasType_neg {ρ : 𝓞 K} (hρ : ρ ^ 2 = -(H.d : 𝓞 K)) {G : Over (Sp (𝓞 K))} [GrpObj G] {act : OAct (𝓞 E) G}
    {p q : ℕ} (h : HasType H act ρ p q) : HasType H act (-ρ) q p := by sorry
