-- Prove2me | Theorems.hex_7a.hex_b8.Thm_GlobalTheory_HTTorsCount_absNorm_pos_coprime
-- name    : GlobalTheory.HTTorsCount.absNorm_pos_coprime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:11:15.423672+00:00
-- url     : https://prove2.me/theorems/7ab8ab6f-5488-5118-882d-20a3f96183d2
-- title:
--   HTTors Count: abs Norm pos coprime
-- statement:
--   The HTTors Count construction uses the abs Norm pos coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorCardKilledByIdealEqAbsNormPow.lean#L13-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorCardKilledByIdealEqAbsNormPow.lean#L13-L44

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_c0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardKilledByIdealModIntEqAbsNormPowStatement
import Definitions.hex_7e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorCardKilledByIdealEqAbsNormPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.HTTorsCount

theorem GlobalTheory.HTTorsCount.absNorm_pos_coprime {K : Type} [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime]
    (𝔟 : Ideal (𝓞 K)) (h : 𝔟 ⊔ Ideal.span {(p : 𝓞 K)} = ⊤) :
    0 < Ideal.absNorm 𝔟 ∧ (Ideal.absNorm 𝔟).Coprime p := by sorry
