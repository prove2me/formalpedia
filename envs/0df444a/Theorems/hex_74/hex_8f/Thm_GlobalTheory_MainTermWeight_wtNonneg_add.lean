-- Prove2me | Theorems.hex_74.hex_8f.Thm_GlobalTheory_MainTermWeight_wtNonneg_add
-- name    : GlobalTheory.MainTermWeight.wtNonneg_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:41:39.464219+00:00
-- url     : https://prove2.me/theorems/748f303e-e419-5606-b9df-4968219be745
-- title:
--   Main Term Weight: wt Nonneg add
-- statement:
--   The Main Term Weight construction uses the wt Nonneg add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/WeightGaugeSubMainTermLeaf.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/WeightGaugeSubMainTermLeaf.lean#L38-L42

import Mathlib
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_c0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TwoMulChainStartIndexAddOneOfOdd
import Definitions.hex_fe.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FactorizationLeFourFifteenths
import Definitions.hex_35.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WeightSubstNonneg
import Definitions.hex_16.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CoeffLeafGaugeSubMainTermEqZeroOnFirstAxisStatement
import Definitions.hex_d1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivLeafGaugeEqPairingAddIntegralStatement
import Definitions.hex_25.hex_32.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HPullWUpGTwoGroupEmbeddingEqRenameStatement
import Definitions.hex_a8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LinearSubstCoordinateWeightNonnegRadiusStatement
import Definitions.hex_e6.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WeightGaugeSubMainTermLeaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds GlobalTheory.MainTerm Classical
open GlobalTheory GlobalTheory.MainTermWeight
open GlobalTheory.WeightSubst
variable {C : Type} [Field C]

theorem GlobalTheory.MainTermWeight.wtNonneg_add (v : AddValuation C (WithTop ℝ)) {τ : Type} (ρ : τ → ℝ) {F G : MvPowerSeries τ C}
    (hF : WtNonneg v ρ F) (hG : WtNonneg v ρ G) : WtNonneg v ρ (F + G) := by sorry
