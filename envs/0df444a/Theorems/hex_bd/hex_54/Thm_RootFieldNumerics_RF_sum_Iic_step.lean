-- Prove2me | Theorems.hex_bd.hex_54.Thm_RootFieldNumerics_RF_sum_Iic_step
-- name    : RootFieldNumerics.RF.sum_Iic_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:25:46.475354+00:00
-- url     : https://prove2.me/theorems/bd547ae0-6b81-52f4-9f14-74e5e7f41e88
-- title:
--   RF: sum Iic step
-- statement:
--   The RF construction uses the sum Iic step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RootFlatOnHodgeOf.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RootFlatOnHodgeOf.lean#L14-L28

import Definitions.hex_a3.hex_4d.Def_Development_WeilBound_CoreStatements_FlagImmersions_TauInInjective
import Definitions.hex_e7.hex_08.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsPoint
import Definitions.hex_0d.hex_13.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NearRecordOfValue
import Definitions.hex_ed.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSystemSplitFibresStatement
import Definitions.hex_ac.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatHermRootLineDegreeStatement
import Definitions.hex_6b.hex_79.Def_Development_WeilBound_CoreStatements_FlagImmersions_RootFlatOnHodgeOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open RootFieldNumerics RootFieldNumerics.RF

theorem RootFieldNumerics.RF.sum_Iic_step {M : Type} [AddCommGroup M] {N : ℕ} (f : Fin N → M) (i : Fin N) :
    f i + -∑ k ∈ Finset.Iic i, f k =
      if h : 0 < (i : ℕ) then -∑ k ∈ Finset.Iic (⟨i - 1, by omega⟩ : Fin N), f k else 0 := by sorry
