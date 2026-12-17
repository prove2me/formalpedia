-- Prove2me | Theorems.hex_65.hex_f0.Thm_P2M_GlobalTheory_Mean4O_Cover_unitAt_of_unitAt___41311f8caf29
-- name    : P2M_GlobalTheory_Mean4O_Cover_unitAt_of_unitAt___41311f8caf29
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:48:36.153362+00:00
-- url     : https://prove2.me/theorems/65f09af1-f8af-5ab2-8561-70a228b21626
-- title:
--   P2 M Global Theory Mean4 O Cover unit At of unit At   41311f8caf29: P2 M Global Theory Mean4 O Cover unit At of unit At   41311f8caf29
-- statement:
--   The P2 M Global Theory Mean4 O Cover unit At of unit At   41311f8caf29 construction uses the P2 M Global Theory Mean4 O Cover unit At of unit At   41311f8caf29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitAtOfCoverUnitAt.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitAtOfCoverUnitAt.lean#L22-L28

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

theorem P2M_GlobalTheory_Mean4O_Cover_unitAt_of_unitAt___41311f8caf29 (V : Cover Y) {z : V.G} {f : Y.Fn} (hr : RegAt (V.π z) f)
    (hu : UnitAt z (V.φ f)) : UnitAt (V.π z) f := by sorry

alias «GlobalTheory».«Mean4O».«Cover».«unitAt_of_unitAt_φ» := P2M_GlobalTheory_Mean4O_Cover_unitAt_of_unitAt___41311f8caf29
