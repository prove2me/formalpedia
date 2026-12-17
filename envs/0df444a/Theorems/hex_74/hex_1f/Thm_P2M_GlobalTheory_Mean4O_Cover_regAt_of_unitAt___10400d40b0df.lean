-- Prove2me | Theorems.hex_74.hex_1f.Thm_P2M_GlobalTheory_Mean4O_Cover_regAt_of_unitAt___10400d40b0df
-- name    : P2M_GlobalTheory_Mean4O_Cover_regAt_of_unitAt___10400d40b0df
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:41:25.794484+00:00
-- url     : https://prove2.me/theorems/741f5e39-1a21-59ed-b9f2-90ec2490e0dc
-- title:
--   P2 M Global Theory Mean4 O Cover reg At of unit At   10400d40b0df: P2 M Global Theory Mean4 O Cover reg At of unit At   10400d40b0df
-- statement:
--   The P2 M Global Theory Mean4 O Cover reg At of unit At   10400d40b0df construction uses the P2 M Global Theory Mean4 O Cover reg At of unit At   10400d40b0df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitAtOfCoverUnitAt.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitAtOfCoverUnitAt.lean#L30-L40

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_b2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricOfSameNorms
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegular
import Definitions.hex_d2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormShiftRationalMultipleLog
import Definitions.hex_c3.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsZeroOfInvOfNotRegularNormal
import Definitions.hex_e0.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverFunctionFieldMapEqStatement
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_cc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtOfCoverUnitAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Cover
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem P2M_GlobalTheory_Mean4O_Cover_regAt_of_unitAt___10400d40b0df (V : Cover Y) {u : Y.Fn} {x : Y.X}
    (h : ∀ x' : V.G, V.π x' = x → UnitAt x' (V.φ u)) : RegAt x u := by sorry

alias «GlobalTheory».«Mean4O».«Cover».«regAt_of_unitAt_φ» := P2M_GlobalTheory_Mean4O_Cover_regAt_of_unitAt___10400d40b0df
