-- Prove2me | Theorems.hex_d6.hex_7e.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Tag_comp_f_52f2fac65e93
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Tag_comp_f_52f2fac65e93
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T10:28:26.586452+00:00
-- url     : https://prove2.me/theorems/d67e342c-fa96-4dc6-a695-81f73e519492
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Tag comp f 52f2fac65e93: P2 M Fubini Study Chow Height Formula  Adr Tag comp f 52f2fac65e93
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Tag comp f 52f2fac65e93 construction uses the P2 M Fubini Study Chow Height Formula  Adr Tag comp f 52f2fac65e93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompF.lean#L53-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompF.lean#L53-L53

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_Tag_comp_f_52f2fac65e93 {S T V : Tag γ s U} (f : S ⟶ T) (g : T ⟶ V) : (f ≫ g).f = f.f ≫ g.f := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Tag».«comp_f» := P2M_FubiniStudyChowHeightFormula__Adr_Tag_comp_f_52f2fac65e93

attribute [defeq] P2M_FubiniStudyChowHeightFormula__Adr_Tag_comp_f_52f2fac65e93
