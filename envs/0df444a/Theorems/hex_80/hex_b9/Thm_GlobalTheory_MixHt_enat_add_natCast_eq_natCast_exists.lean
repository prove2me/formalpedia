-- Prove2me | Theorems.hex_80.hex_b9.Thm_GlobalTheory_MixHt_enat_add_natCast_eq_natCast_exists
-- name    : GlobalTheory.MixHt.enat_add_natCast_eq_natCast_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:46:48.858269+00:00
-- url     : https://prove2.me/theorems/80b96d39-1739-53d4-8138-8aac476a0282
-- title:
--   Mix Ht: enat add nat Cast eq nat Cast exists
-- statement:
--   The Mix Ht construction uses the enat add nat Cast eq nat Cast exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoheightOneIffPointClosureDimProjArith.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoheightOneIffPointClosureDimProjArith.lean#L14-L17

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_3a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoheightAddPointClosureDimEqDimStatement
import Definitions.hex_f1.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPointClosureDimBasicProjArithAmbientStatement
import Definitions.hex_8e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoheightOneIffPointClosureDimProjArith
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
set_option autoImplicit false
open GlobalTheory GlobalTheory.MixHt

theorem GlobalTheory.MixHt.enat_add_natCast_eq_natCast_exists {c : ℕ∞} {a b : ℕ} (h : c + (a : ℕ∞) = (b : ℕ∞)) : ∃ n : ℕ, c = n ∧ n + a = b := by sorry
