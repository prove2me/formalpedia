-- Prove2me | Theorems.hex_9d.hex_d3.Thm_GlobalTheory_CompanionTheory_MirSides_modPow_one_eq
-- name    : GlobalTheory.CompanionTheory.MirSides.modPow_one_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T22:57:49.178345+00:00
-- url     : https://prove2.me/theorems/9dd348f1-0c59-5273-802d-da4262b9493c
-- title:
--   Mir Sides: mod Pow one eq
-- statement:
--   The Mir Sides construction uses the mod Pow one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SideTermIdentity.lean#L76-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SideTermIdentity.lean#L76-L80

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
import Definitions.hex_7c.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SideTermIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirSides
open Matrix PositivityTheory.RgEis PositivityTheory.RgEis.MG
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GlobalTheory.CompanionTheory.CMMirror
open scoped NumberField.AdeleRing
open NumberField
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Type} [Group G]

theorem GlobalTheory.CompanionTheory.MirSides.modPow_one_eq (x : IdeleGroup k) :
    modPow x 1 = Complex.exp ((adStd k).lg x : ℝ) := by sorry
