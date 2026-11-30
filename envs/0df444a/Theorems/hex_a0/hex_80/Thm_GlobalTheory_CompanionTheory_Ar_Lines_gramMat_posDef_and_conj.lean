-- Prove2me | Theorems.hex_a0.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Lines_gramMat_posDef_and_conj
-- name    : GlobalTheory.CompanionTheory.Ar.Lines.gramMat_posDef_and_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:10:50.925497+00:00
-- url     : https://prove2.me/theorems/a0806adb-26fc-5671-925d-05a6668bd9cc
-- title:
--   Lines: gram Mat pos Def and conj
-- statement:
--   The Lines construction uses the gram Mat pos Def and conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/GramMatrixPosDefConjugate.lean#L64-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/GramMatrixPosDefConjugate.lean#L64-L82

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_9f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMat
import Definitions.hex_45.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMatrixPosDefConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.Lines Matrix
open scoped ComplexOrder nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Lines

theorem GlobalTheory.CompanionTheory.Ar.Lines.gramMat_posDef_and_conj : ∀ (L : Type) [Field L] [NumberField L] (B : HermitianBundle.{0} L)
    (i : ℕ) (f : Fin i → B.carrier), LinearIndependent (𝓞 L) f →
    (∀ σ, (gramMat B σ f).PosDef) ∧
      ∀ σ, gramMat B (ComplexEmbedding.conjugate σ) f = (gramMat B σ f).map (starRingEnd ℂ) := by sorry
