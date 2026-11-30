-- Prove2me | Theorems.hex_64.hex_58.Thm_GlobalTheory_CompanionTheory_MirPsiPair_unip_fixes
-- name    : GlobalTheory.CompanionTheory.MirPsiPair.unip_fixes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:28:30.626842+00:00
-- url     : https://prove2.me/theorems/6458d5c9-1ba4-50e7-ba3e-a7e8ce481854
-- title:
--   Mir Psi Pair: unip fixes
-- statement:
--   The Mir Psi Pair construction uses the unip fixes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingMirabolicVanishing.lean#L53-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingMirabolicVanishing.lean#L53-L71

import Mathlib
import Definitions.hex_be.hex_1c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_CuspLinesIrr
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_21.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCharacterEq
import Definitions.hex_36.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGlLastRowEq
import Definitions.hex_b3.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedKernelConjugation
import Definitions.hex_e1.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingMirabolicVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir Zc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirPsiPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.MirPsiPair.unip_fixes (ψ : AddChar k Circle) (hψ : Continuous ψ) (h1 : ψ ≠ 1) (n : ℕ) {V : Type}
    [AddCommGroup V] [Module ℂ V] (T : Representation ℂ (Mir k (n + 1)) V) (hT : IsSmooth T)
    (hsub : Subsingleton (TwJacquet T (MirUin k (n + 1)) (mirChar k ψ n)))
    (u : MirUin k (n + 1)) (v : V) : T (u : Mir k (n + 1)) v = v := by sorry
