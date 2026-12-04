-- Prove2me | Theorems.hex_8e.hex_42.Thm_P2M_GlobalTheory_FlagTan_isUnit_unip__26483c9f59b4
-- name    : P2M_GlobalTheory_FlagTan_isUnit_unip__26483c9f59b4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:43:20.052756+00:00
-- url     : https://prove2.me/theorems/8e422572-b3cc-594e-93bd-0cd7ad8a374a
-- title:
--   P2 M Global Theory Flag Tan is Unit unip  26483c9f59b4: P2 M Global Theory Flag Tan is Unit unip  26483c9f59b4
-- statement:
--   The P2 M Global Theory Flag Tan is Unit unip  26483c9f59b4 construction uses the P2 M Global Theory Flag Tan is Unit unip  26483c9f59b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocalRingTrivSqZeroExt.lean#L210-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocalRingTrivSqZeroExt.lean#L210-L211

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ChartCoverFOfSecBaseChange
import Definitions.hex_c4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeComposeInvertBaseChangeTriangular
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_f4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFrameChangeByMatrices
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.FrameEval
open GlobalTheory GlobalTheory.FlagTan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
open TrivSqZeroExt hiding map lift
variable {K : Type} [Field K]
variable (K) {M : Type} [AddCommGroup M]
variable {K} [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]

theorem P2M_GlobalTheory_FlagTan_isUnit_unip__26483c9f59b4 (N : FIx Dw → M) : IsUnit (unip₀ K N) := by sorry

alias «GlobalTheory».«FlagTan».«isUnit_unip₀» := P2M_GlobalTheory_FlagTan_isUnit_unip__26483c9f59b4
