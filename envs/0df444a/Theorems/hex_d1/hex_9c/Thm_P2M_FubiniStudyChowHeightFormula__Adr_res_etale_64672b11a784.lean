-- Prove2me | Theorems.hex_d1.hex_9c.Thm_P2M_FubiniStudyChowHeightFormula__Adr_res_etale_64672b11a784
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_res_etale_64672b11a784
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:06.589117+00:00
-- url     : https://prove2.me/theorems/d19cb440-35f8-5a5e-8d89-d8f6f91433f8
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr res etale 64672b11a784: P2 M Fubini Study Chow Height Formula  Adr res etale 64672b11a784
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr res etale 64672b11a784 construction uses the P2 M Fubini Study Chow Height Formula  Adr res etale 64672b11a784 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L142-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L142-L149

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
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}

theorem P2M_FubiniStudyChowHeightFormula__Adr_res_etale_64672b11a784 {U V : X.affineOpens} (h : V.1 ≤ U.1) : (Sec.res s h : Sec s U.1 →+* Sec s V.1).Etale := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«res_etale» := P2M_FubiniStudyChowHeightFormula__Adr_res_etale_64672b11a784
