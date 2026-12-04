-- Prove2me | Theorems.hex_70.hex_c8.Thm_RootFieldNumerics_Ref_samePot_trans_rsmul
-- name    : RootFieldNumerics.Ref.samePot_trans_rsmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:17:00.441231+00:00
-- url     : https://prove2.me/theorems/70c80e86-ff75-5227-909e-8a6b7c3e139f
-- title:
--   Ref: same Pot trans rsmul
-- statement:
--   The Ref construction uses the same Pot trans rsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SamePotTransRsmul.lean#L130-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SamePotTransRsmul.lean#L130-L153

import Mathlib
import Definitions.hex_a4.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionPotentialPullback
import Definitions.hex_a2.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexed
import Definitions.hex_ad.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyReindexed
import Definitions.hex_ec.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphicStatement
import Definitions.hex_3c.hex_3e.Def_Development_WeilBound_CoreStatements_FlagImmersions_SamePotTransRsmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Chg
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm blockFnField)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}

theorem RootFieldNumerics.Ref.samePot_trans_rsmul {P Q Q' T : LocPot X} (c : ℝ) (h₁ : PB.SamePot A Set.univ P (Q.rsmul c))
    (h₂ : PB.SamePot A Set.univ Q' T) (hQ : ∀ x, ∀ᶠ y in nhds x, Q.φ x y = Q'.φ x y) :
    PB.SamePot A Set.univ P (T.rsmul c) := by sorry
