-- Prove2me | Theorems.hex_75.hex_de.Thm_GlobalTheory_CompanionTheory_GE_Family_map_pow_le_vanIdeal
-- name    : GlobalTheory.CompanionTheory.GE.Family.map_pow_le_vanIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:23:19.661281+00:00
-- url     : https://prove2.me/theorems/75de2bf0-eea6-5652-a6f3-4f437614ff36
-- title:
--   Family: map pow le van Ideal
-- statement:
--   The Family construction uses the map pow le van Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThickeningVanishingIdealSystem.lean#L86-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThickeningVanishingIdealSystem.lean#L86-L94

import Mathlib
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_dd.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsForm
import Definitions.hex_7a.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartVanishingKillsFormMulPow
import Definitions.hex_85.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedImmersionPullbackKernelSup
import Definitions.hex_25.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningSectionHomogeneousForm
import Definitions.hex_1b.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningVanishingIdealSystem
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
open GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Family
variable {R : Type} [CommRing R] {N : ℕ}

theorem GlobalTheory.CompanionTheory.GE.Family.map_pow_le_vanIdeal {Y : Scheme.{0}} (I : Ideal R) (e : ℕ)
    (a : Y ⟶ (thickObj R I e (PO R N)).left) :
    (I ^ (e + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R) ≤ vanIdeal (a ≫ thickι R I N e) := by sorry
