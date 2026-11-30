-- Prove2me | Theorems.hex_b2.hex_91.Thm_PositivityTheory_Xgp_c_fm_exists_flags_dualflag_step_le
-- name    : PositivityTheory.Xgp.c_fm_exists_flags_dualflag.step_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:11:57.808255+00:00
-- url     : https://prove2.me/theorems/b2913950-b979-4b3c-b1d8-ef218a425025
-- title:
--   c fm exists flags dualflag: step le
-- statement:
--   The c fm exists flags dualflag construction uses the step le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCFmExistsFlagsDualflag.lean#L85-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCFmExistsFlagsDualflag.lean#L85-L124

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

theorem PositivityTheory.Xgp.c_fm_exists_flags_dualflag.step_le {c : Fin r → M} (hc : LinearIndependent G c) (w : Fin r → N)
    {F u : Matrix (Fin r) (Fin r) G} (hF : IsUnit F.det) (hu : IsUnit u.det)
    (h : ∀ i, flagStep G (colFrame c u) i = flagStep G (colFrame c F) i) (i : ℕ) :
    flagStep G (fun k => colFrame w Fᵀ⁻¹ k.rev) i ≤ flagStep G (fun k => colFrame w uᵀ⁻¹ k.rev) i := by sorry
