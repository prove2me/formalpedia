-- Prove2me | Theorems.hex_4d.hex_2c.Thm_GlobalTheory_T_balancedPsdRationalRadicalCone_subset_intCone
-- name    : GlobalTheory.T.balancedPsdRationalRadicalCone_subset_intCone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:05:16.944486+00:00
-- url     : https://prove2.me/theorems/4d2cec7d-0d25-52b9-a60e-9bdecc9cea42
-- title:
--   T: balanced Psd Rational Radical Cone subset int Cone
-- statement:
--   The T construction uses the balanced Psd Rational Radical Cone subset int Cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BalancedPsdRationalRadicalConeSubsetIntConeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BalancedPsdRationalRadicalConeSubsetIntConeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_61.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedPsdRationalRadicalConeSubsetIntCone
import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_c1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdConeStatement
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictIff
import Definitions.hex_b2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedPsdRationalRadicalConeSubsetIntConeStatement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.balancedPsdRationalRadicalCone_subset_intCone : ∀ (O : Type) [CommRing O] [Module.Finite ℤ O] [Module.Free ℤ O] (bar : O → O) (X : Type) [AddCommGroup X] [Module O X], psdCone bar X ⊆ psdCone (id : ℤ → ℤ) X := by sorry
