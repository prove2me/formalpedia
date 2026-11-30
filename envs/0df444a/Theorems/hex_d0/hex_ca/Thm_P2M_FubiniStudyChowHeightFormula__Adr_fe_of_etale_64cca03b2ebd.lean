-- Prove2me | Theorems.hex_d0.hex_ca.Thm_P2M_FubiniStudyChowHeightFormula__Adr_fe_of_etale_64cca03b2ebd
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_fe_of_etale_64cca03b2ebd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:05:07.784431+00:00
-- url     : https://prove2.me/theorems/d0ca7f38-0069-5636-8fa6-30af6d86937a
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr fe of etale 64cca03b2ebd: P2 M Fubini Study Chow Height Formula  Adr fe of etale 64cca03b2ebd
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr fe of etale 64cca03b2ebd construction uses the P2 M Fubini Study Chow Height Formula  Adr fe of etale 64cca03b2ebd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L44-L48

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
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
variable {P A B C : Type} [CommRing P] [CommRing A] [CommRing B] [CommRing C]

theorem P2M_FubiniStudyChowHeightFormula__Adr_fe_of_etale_64cca03b2ebd {t : P →+* A} (ht : t.Etale) : t.FormallyEtale := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«fe_of_etale» := P2M_FubiniStudyChowHeightFormula__Adr_fe_of_etale_64cca03b2ebd
