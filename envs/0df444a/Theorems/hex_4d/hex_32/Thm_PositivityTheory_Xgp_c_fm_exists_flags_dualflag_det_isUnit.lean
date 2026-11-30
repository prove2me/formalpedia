-- Prove2me | Theorems.hex_4d.hex_32.Thm_PositivityTheory_Xgp_c_fm_exists_flags_dualflag_det_isUnit
-- name    : PositivityTheory.Xgp.c_fm_exists_flags_dualflag.det_isUnit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:09:47.768173+00:00
-- url     : https://prove2.me/theorems/4d322428-f148-5f89-974b-e459400fa546
-- title:
--   c fm exists flags dualflag: det is Unit
-- statement:
--   The c fm exists flags dualflag construction uses the det is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCFmExistsFlagsDualflag.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCFmExistsFlagsDualflag.lean#L22-L32

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_e3.hex_1e.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCFmExistsFlagsDualflag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_fm_exists_flags_dualflag
variable {G M N : Type} [Field G] [AddCommGroup M] [Module G M] [AddCommGroup N] [Module G N] {r : ℕ}

theorem PositivityTheory.Xgp.c_fm_exists_flags_dualflag.det_isUnit {c : Fin r → M} {F : Matrix (Fin r) (Fin r) G} (h : LinearIndependent G (colFrame c F)) :
    IsUnit F.det := by sorry
