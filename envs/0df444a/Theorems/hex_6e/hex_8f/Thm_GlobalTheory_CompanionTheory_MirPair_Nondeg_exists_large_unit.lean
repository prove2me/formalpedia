-- Prove2me | Theorems.hex_6e.hex_8f.Thm_GlobalTheory_CompanionTheory_MirPair_Nondeg_exists_large_unit
-- name    : GlobalTheory.CompanionTheory.MirPair.Nondeg.exists_large_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:01:07.300484+00:00
-- url     : https://prove2.me/theorems/6e8ff0ce-fe56-5b33-99c9-0b55fa32d09b
-- title:
--   Nondeg: exists large unit
-- statement:
--   The Nondeg construction uses the exists large unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicPairingConductorExtension.lean#L43-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicPairingConductorExtension.lean#L43-L60

import Mathlib
import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
import Definitions.hex_83.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCoefficientContinuous
import Definitions.hex_5e.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedBoxIntegralIdentity
import Definitions.hex_07.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelNonvanishingStatement
import Definitions.hex_32.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingConductorVanishingStatement
import Definitions.hex_94.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingDepthVanishingStatement
import Definitions.hex_8b.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedSmallShearStatement
import Definitions.hex_dc.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearPreservesBoxMembershipStatement
import Definitions.hex_65.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearOrbitFiniteStatement
import Definitions.hex_7f.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingConductorExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.BZOnto.PerpSmall ValuativeRel Zc
open scoped Topology
open GlobalTheory.CompanionTheory.MirPair
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirPair GlobalTheory.CompanionTheory.MirPair.Nondeg

theorem GlobalTheory.CompanionTheory.MirPair.Nondeg.exists_large_unit {k : Type} [Field k] [ValuativeRel k] (c r t₀ : kˣ) :
    ∃ t : kˣ, valuation k (t₀ : k) ≤ valuation k (t : k) ∧
      valuation k ((c * t⁻¹ : kˣ) : k) ≤ valuation k (r : k) := by sorry
