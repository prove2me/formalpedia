-- Prove2me | Theorems.hex_a3.hex_86.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Tag_id_f_012b2d1c0ce3
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Tag_id_f_012b2d1c0ce3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T10:26:48.469523+00:00
-- url     : https://prove2.me/theorems/a38675e2-908b-5c7d-b503-57e1c9e7c3e3
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Tag id f 012b2d1c0ce3: P2 M Fubini Study Chow Height Formula  Adr Tag id f 012b2d1c0ce3
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Tag id f 012b2d1c0ce3 construction uses the P2 M Fubini Study Chow Height Formula  Adr Tag id f 012b2d1c0ce3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompF.lean#L55-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompF.lean#L55-L55

import Mathlib
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_4b.hex_5b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}}
variable {γ : DividedPowers I} {s : X ⟶ Sp R} {K : Type} {U : K → X.Opens}

theorem P2M_FubiniStudyChowHeightFormula__Adr_Tag_id_f_012b2d1c0ce3 (S : Tag γ s U) : Tag.Hom.f (𝟙 S) = 𝟙 S.T := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Tag».«id_f» := P2M_FubiniStudyChowHeightFormula__Adr_Tag_id_f_012b2d1c0ce3

attribute [defeq] P2M_FubiniStudyChowHeightFormula__Adr_Tag_id_f_012b2d1c0ce3
