-- Prove2me | Theorems.hex_86.hex_77.Thm_RootFieldNumerics_Pc_abs_prod_sub_prod_le
-- name    : RootFieldNumerics.Pc.abs_prod_sub_prod_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:59:15.777676+00:00
-- url     : https://prove2.me/theorems/8677511e-13a4-426f-8c4b-37a6ab45d3c0
-- title:
--   Pc: abs prod sub prod le
-- statement:
--   The Pc construction uses the abs prod sub prod le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/LinearRootPowerLipschitz.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/LinearRootPowerLipschitz.lean#L9-L30

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_2c.hex_19.Def_Development_WeilBound_CoreStatements_FlagImmersions_MapProdLinear
import Definitions.hex_9e.hex_8c.Def_Development_WeilBound_CoreStatements_FlagImmersions_LinearRootPowerLipschitz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics RootFieldNumerics.Pc

theorem RootFieldNumerics.Pc.abs_prod_sub_prod_le {ι : Type} (s : Finset ι) (a b : ι → ℝ) (δ : ℝ)
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) (h : ∀ i, |a i - b i| ≤ δ) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ s.card * δ := by sorry
