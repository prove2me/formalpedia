-- Prove2me | Theorems.hex_70.hex_be.Thm_GlobalTheory_Ex_OneLevel_compat_of_not_dvd
-- name    : GlobalTheory.Ex.OneLevel.compat_of_not_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:06:51.363791+00:00
-- url     : https://prove2.me/theorems/70be262c-2f58-533c-bae7-2d8504e18cc9
-- title:
--   One Level: compat of not dvd
-- statement:
--   The One Level construction uses the compat of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsObjectWithThetaPointOfDegenerationSeries.lean#L88-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsObjectWithThetaPointOfDegenerationSeries.lean#L88-L108

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_aa.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MemOfIsIntegralElem
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_69.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcTorsionValuesNormsIntegralPositive
import Definitions.hex_d4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EvalTwistTxEqZeroOfAevalArcTx
import Definitions.hex_8d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSeriesIdentityPrincipleComplexPointsStatement
import Definitions.hex_96.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemThetaPointsOfClosureCosetConditionStatement
import Definitions.hex_ce.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsObjectWithThetaPointOfDegenerationSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.OneLevel
open Polynomial

theorem GlobalTheory.Ex.OneLevel.compat_of_not_dvd {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) {N : ℕ} (hN : 0 < N) (hdN : ¬ H.d ∣ N) {K : Type} [Field K] {ζ ρ : K}
    (hζ : IsPrimitiveRoot ζ N) (hρ : ρ ^ 2 = -(H.d : K)) : Compat H N ζ ρ := by sorry
