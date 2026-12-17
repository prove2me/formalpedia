-- Prove2me | Theorems.hex_91.hex_77.Thm_GlobalTheory_HSAmp_eventually_poly_mul_pow_le_exp
-- name    : GlobalTheory.HSAmp.eventually_poly_mul_pow_le_exp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:14:03.332491+00:00
-- url     : https://prove2.me/theorems/91772508-a450-52d8-9ba0-5cb64bbe78cc
-- title:
--   HSAmp: eventually poly mul pow le exp
-- statement:
--   The HSAmp construction uses the eventually poly mul pow le exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupNormBallCountAsymptoticGramDeterminant.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupNormBallCountAsymptoticGramDeterminant.lean#L13-L32

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_69.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicMorseSectionsMLAddAUniformStatement
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChernTopPowerVolumeDensityRatioStatement
import Definitions.hex_0e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCardSupNormBallLeGramDetStatement
import Definitions.hex_93.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupNormBallCountAsymptoticGramDeterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
open GlobalTheory GlobalTheory.HSAmp

theorem GlobalTheory.HSAmp.eventually_poly_mul_pow_le_exp (c C t : ℝ) (n : ℕ) (hC : 1 ≤ C) (ht : Real.log C < t) :
    ∀ᶠ m : ℕ in atTop, c * (m : ℝ) ^ n * C ^ m ≤ Real.exp (t * m) := by sorry
