-- Prove2me | Theorems.hex_ac.hex_fb.Thm_P2M_GlobalTheory_Amb_isIntegral_of_polyCovered__d93e4d2c14c2
-- name    : P2M_GlobalTheory_Amb_isIntegral_of_polyCovered__d93e4d2c14c2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:44:57.542301+00:00
-- url     : https://prove2.me/theorems/acfb1217-b86d-577f-9c81-2c49201ca18d
-- title:
--   P2 M Global Theory Amb is Integral of poly Covered  d93e4d2c14c2: P2 M Global Theory Amb is Integral of poly Covered  d93e4d2c14c2
-- statement:
--   The P2 M Global Theory Amb is Integral of poly Covered  d93e4d2c14c2 construction uses the P2 M Global Theory Amb is Integral of poly Covered  d93e4d2c14c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/PolyCons.lean#L60-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/PolyCons.lean#L60-L87

import Mathlib
import Definitions.hex_9b.hex_10.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyDef
import Definitions.hex_93.hex_4a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyCons
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Amb
variable {k : Type} [CommRing k]

theorem P2M_GlobalTheory_Amb_isIntegral_of_polyCovered__d93e4d2c14c2 [IsDomain k] {X : Scheme.{0}} (f : X ⟶ Sp k) (d : ℕ) (h : PolyCovered f d) :
    IsIntegral X := by sorry

alias «GlobalTheory».«Amb».«isIntegral_of_polyCovered'» := P2M_GlobalTheory_Amb_isIntegral_of_polyCovered__d93e4d2c14c2
