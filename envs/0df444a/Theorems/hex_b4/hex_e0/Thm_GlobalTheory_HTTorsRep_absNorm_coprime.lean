-- Prove2me | Theorems.hex_b4.hex_e0.Thm_GlobalTheory_HTTorsRep_absNorm_coprime
-- name    : GlobalTheory.HTTorsRep.absNorm_coprime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:10:53.272674+00:00
-- url     : https://prove2.me/theorems/b4e05a83-3d27-59c7-abc2-0e5956d2584b
-- title:
--   HTTors Rep: abs Norm coprime
-- statement:
--   The HTTors Rep construction uses the abs Norm coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionSubgroupSchemes.lean#L16-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionSubgroupSchemes.lean#L16-L49

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_34.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSubgroupSchemes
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
noncomputable section
open GlobalTheory GlobalTheory.HTTorsRep

theorem GlobalTheory.HTTorsRep.absNorm_coprime {K : Type} [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime] (𝔟 : Ideal (𝓞 K))
    (h : 𝔟 ⊔ Ideal.span {(p : 𝓞 K)} = ⊤) : (Ideal.absNorm 𝔟).Coprime p := by sorry
