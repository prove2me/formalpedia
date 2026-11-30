-- Prove2me | Theorems.hex_8b.hex_94.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_BasisW_monW_basis
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.BasisW.monW_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:57:21.147052+00:00
-- url     : https://prove2.me/theorems/8b9428a4-0bfb-5e26-a62e-01ba44ef0cb2
-- title:
--   Basis W: mon W basis
-- statement:
--   The Basis W construction uses the mon W basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialFormsBasis.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialFormsBasis.lean#L46-L52

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_72.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegOneEMul
import Definitions.hex_d2.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormsBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.BasisW
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
variable {K : Type} [Field K] {n d : ℕ}

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.BasisW.monW_basis : ∀ {K : Type} [Field K] {n d : ℕ} (a : ℕ), ∃ b : Module.Basis (Gam n d × {D : Finset (E n d) // D.card = a}) K (Om K (Lr K n d) a), ∀ p, b p = monW K p.1 p.2 := by sorry
