-- Prove2me | Theorems.hex_8f.hex_d6.Thm_GlobalTheory_CompanionTheory_RgGu_PsiGP_isOpen_dpow_ker
-- name    : GlobalTheory.CompanionTheory.RgGu.PsiGP.isOpen_dpow_ker
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:25:57.988966+00:00
-- url     : https://prove2.me/theorems/8fd6dd37-8c32-5722-b8d1-6dcbffb93d8b
-- title:
--   Psi GP: is Open dpow ker
-- statement:
--   The Psi GP construction uses the is Open dpow ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PsiGpCommutationHolds.lean#L333-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PsiGpCommutationHolds.lean#L333-L334

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_80.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoFunSmooth
import Definitions.hex_94.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirProjEqOneOfMem
import Definitions.hex_70.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinus
import Definitions.hex_e1.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingMirabolicVanishing
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjContinuousStatement
import Definitions.hex_68.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HGPClosedStatement
import Definitions.hex_07.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHGPIffParabolicStatement
import Definitions.hex_a0.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjLeviFormulaStatement
import Definitions.hex_02.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjUnipotentStatement
import Definitions.hex_a7.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjUnipotentSurjectiveStatement
import Definitions.hex_9e.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionTwistedKernelStatement
import Definitions.hex_1a.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PsiGpCommutationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgGu GlobalTheory.CompanionTheory.RgGu.PsiGP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m j : ℕ} (ρ : GRep k m) (τ : MRep k j)

theorem GlobalTheory.CompanionTheory.RgGu.PsiGP.isOpen_dpow_ker (n : ℕ) (s : ℝ) : IsOpen ((dpow (k := k) n s).ker : Set (GL (Fin n) k)) := by sorry
