-- Prove2me | Theorems.hex_ab.hex_e9.Thm_GlobalTheory_Mean4O_ReadsProj_smooth_iff
-- name    : GlobalTheory.Mean4O.ReadsProj.smooth_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:19:57.872825+00:00
-- url     : https://prove2.me/theorems/abe98861-f183-5196-bd50-09141e61867c
-- title:
--   Reads Proj: smooth iff
-- statement:
--   The Reads Proj construction uses the smooth iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HalfWeightLocPot.lean#L125-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HalfWeightLocPot.lean#L125-L128

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictChernPart
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_a9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartDirectionalDerivativeRegularCoordinate
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfWeightLocPot
import Theorems.hex_2c.hex_52.Thm_GlobalTheory_IsAlgAtlas_smooth_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory GlobalTheory.ArInt GlobalTheory.Mean4O GlobalTheory.CxPts
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.ReadsProj
open ProjSpace
variable (N : ℕ)

theorem GlobalTheory.Mean4O.ReadsProj.smooth_iff (u : CxPts (PSpace.str ℤ N) σ₀ → ℝ) :
    (ProjAn.finAtlas ℤ σ₀ N).Smooth u ↔ ∀ y, CInfAt u y := by sorry
