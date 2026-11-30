-- Prove2me | Theorems.hex_5c.hex_20.Thm_PositivityTheory_HtPt_Hcptgen_isIntegral_tensor
-- name    : PositivityTheory.HtPt.Hcptgen.isIntegral_tensor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:47:50.085671+00:00
-- url     : https://prove2.me/theorems/5c2080f5-83ef-542c-9aa2-cf4e0a08761a
-- title:
--   Hcptgen: is Integral tensor
-- statement:
--   The Hcptgen construction uses the is Integral tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HcptgenGen.lean#L65-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HcptgenGen.lean#L65-L88

import Mathlib
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_9a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HostGeneratorPowFourTraceNormModEight
import Definitions.hex_57.hex_20.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HcptgenGen
import Theorems.hex_0e.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_isIntegral_tensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Hcptgen
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open scoped TensorProduct

theorem PositivityTheory.HtPt.Hcptgen.isIntegral_tensor {O Ω₀ F : Type} [CommRing O] [Field Ω₀] [CharZero Ω₀] [Field F] [Algebra O Ω₀]
    [Algebra O F] (hF : ∀ u : F, IsAlgebraic ℤ u) : Algebra.IsIntegral Ω₀ (Ω₀ ⊗[O] F) := by sorry
