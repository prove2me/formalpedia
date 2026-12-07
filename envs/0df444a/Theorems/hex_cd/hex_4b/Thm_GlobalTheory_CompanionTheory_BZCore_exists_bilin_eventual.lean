-- Prove2me | Theorems.hex_cd.hex_4b.Thm_GlobalTheory_CompanionTheory_BZCore_exists_bilin_eventual
-- name    : GlobalTheory.CompanionTheory.BZCore.exists_bilin_eventual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:45:25.784511+00:00
-- url     : https://prove2.me/theorems/cd4b419e-82ca-5b6b-b549-90c6e6c1c520
-- title:
--   BZCore: exists bilin eventual
-- statement:
--   The BZCore construction uses the exists bilin eventual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingTwistedModulus.lean#L38-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingTwistedModulus.lean#L38-L63

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_b8.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClopenCoset
import Definitions.hex_3a.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZpowMulVec
import Definitions.hex_00.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeScalingLawsStatement
import Definitions.hex_df.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairingLatticeRefinementCardStatement
import Definitions.hex_0d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenStandardLatticeStabilizerStatement
import Definitions.hex_4c.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrbitGLNearOneStatement
import Definitions.hex_48.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaximumPrincipleLatticeFunctionsStatement
import Definitions.hex_cc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionLatticeIndicatorSumStatement
import Definitions.hex_43.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingTwistedModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair GlobalTheory.CompanionTheory.BZCore
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZCore

theorem GlobalTheory.CompanionTheory.BZCore.exists_bilin_eventual {V V' ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (l : Filter ι) [l.NeBot] (G : V → V' → ι → ℂ)
    (h1 : ∀ a b a' i, G (a + b) a' i = G a a' i + G b a' i)
    (h2 : ∀ a a' b' i, G a (a' + b') i = G a a' i + G a b' i)
    (h3 : ∀ (t : ℂ) a a' i, G (t • a) a' i = t * G a a' i)
    (h4 : ∀ (t : ℂ) a a' i, G a (t • a') i = t * G a a' i)
    (H : ∀ a a', ∃ v : ℂ, ∀ᶠ i in l, G a a' i = v) :
    ∃ β : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ, ∀ a a', ∀ᶠ i in l, G a a' i = β a a' := by sorry
