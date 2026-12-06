-- Prove2me | Theorems.hex_89.hex_e9.Thm_GlobalTheory_LieVB_appLE_sec_epsZero_epsFn
-- name    : GlobalTheory.LieVB.appLE_sec_epsZero_epsFn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:36:01.349405+00:00
-- url     : https://prove2.me/theorems/89e9e4e4-b401-5eb5-a189-9ec6eaf575e4
-- title:
--   Lie VB: app LE sec eps Zero eps Fn
-- statement:
--   The Lie VB construction uses the app LE sec eps Zero eps Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppLESecEpsZeroEpsFn.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppLESecEpsZeroEpsFn.lean#L29-L37

import Mathlib
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_be.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberSpecAffineOpenFunctionsBijectiveStatement
import Definitions.hex_91.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppLESecEpsZeroEpsFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.LieVB
open GlobalTheory.Conormal
open GlobalTheory GlobalTheory.LieVB
variable {O : Type} [CommRing O]

theorem GlobalTheory.LieVB.appLE_sec_epsZero_epsFn {V : (Sp O).Opens} {T : (specO O (DualNumber O)).left.Opens}
    (h : V ≤ sec (epsZero O) ⁻¹ᵁ T) :
    (sec (epsZero O)).appLE T V h (resG _ le_top (epsFn O)) = 0 := by sorry
