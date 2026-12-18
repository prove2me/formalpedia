-- Prove2me | Theorems.hex_4e.hex_27.Thm_GlobalTheory_W1_Lef_mapL_apply
-- name    : GlobalTheory.W1.Lef.mapL_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:37:44.649664+00:00
-- url     : https://prove2.me/theorems/4e27dc81-bc13-55c2-9f5c-d914d8f8a16f
-- title:
--   Lef: map L apply
-- statement:
--   The Lef construction uses the map L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GermCompatId.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GermCompatId.lean#L34-L35

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_80.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SortSign
import Definitions.hex_63.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KaehlerOneFormsToExtensionDeRhamMulSelf
import Definitions.hex_1b.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDualBasis
import Definitions.hex_05.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GermCompatId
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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR GlobalTheory.PD KaehlerDifferential
open GlobalTheory GlobalTheory.W1 GlobalTheory.W1.Lef

theorem GlobalTheory.W1.Lef.mapL_apply (K L : Type) [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    (ω : DR ℂ K) : mapL K L ω = mapDR ℂ K L ω := by sorry
