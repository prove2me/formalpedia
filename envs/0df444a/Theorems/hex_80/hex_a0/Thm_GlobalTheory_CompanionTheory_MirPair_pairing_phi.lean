-- Prove2me | Theorems.hex_80.hex_a0.Thm_GlobalTheory_CompanionTheory_MirPair_pairing_phi
-- name    : GlobalTheory.CompanionTheory.MirPair.pairing_phi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:58:52.119188+00:00
-- url     : https://prove2.me/theorems/80a05b4a-f2c6-56e3-92cd-71b0fc76b873
-- title:
--   Mir Pair: pairing phi
-- statement:
--   The Mir Pair construction uses the pairing phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingMirabolicSmooth.lean#L22-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingMirabolicSmooth.lean#L22-L65

import Mathlib
import Definitions.hex_be.hex_1c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_CuspLinesIrr
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
import Definitions.hex_f6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicEvaluationLinearStatement
import Definitions.hex_32.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingConductorVanishingStatement
import Definitions.hex_62.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedInvariantPairingCharacterStatement
import Definitions.hex_31.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingDepthInductionStatement
import Definitions.hex_4d.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingConductorShiftStatement
import Definitions.hex_10.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingConductorExtensionStatement
import Definitions.hex_97.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingMirabolicSmooth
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirPair

theorem GlobalTheory.CompanionTheory.MirPair.pairing_phi : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (n s : ℕ) (V V' : Type) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] (T : Representation ℂ (Mir k (n + 1)) V) (T' : Representation ℂ (Mir k (n + 1)) V'),
    IsSmooth T → IsSmooth T' → ∀ B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ,
    (∀ (p : Mir k (n + 1)) v v', B (T p v) (T' p v') =
      ((detChar (Fin (n + 1 + 1)) (absPow k (s : ℂ)) (p : GL (Fin (n + 1 + 1)) k) : ℂˣ) : ℂ) * B v v') →
    (∀ v, v ≠ 0 → ∃ v', B v v' ≠ 0) →
    ∃ B' : TwJacquet T (MirUin k (n + 1)) (mirChar k ψ n) →ₗ[ℂ]
        TwJacquet T' (MirUin k (n + 1)) (mirChar k ψ⁻¹ n) →ₗ[ℂ] ℂ,
      (∀ (p : Mir k n) w w', B' (phiMinus k ψ T p w) (phiMinus k ψ⁻¹ T' p w') =
        ((detChar (Fin (n + 1)) (absPow k ((s + 1 : ℕ) : ℂ)) (p : GL (Fin (n + 1)) k) : ℂˣ) : ℂ) * B' w w') ∧
      (∀ w, w ≠ 0 → ∃ w', B' w w' ≠ 0) := by sorry
