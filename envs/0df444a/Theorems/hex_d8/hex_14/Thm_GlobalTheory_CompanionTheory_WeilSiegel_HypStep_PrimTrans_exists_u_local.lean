-- Prove2me | Theorems.hex_d8.hex_14.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_PrimTrans_exists_u_local
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimTrans.exists_u_local
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:05:36.650408+00:00
-- url     : https://prove2.me/theorems/d814f223-4a6d-522a-bd72-8768422ce1db
-- title:
--   Prim Trans: exists u local
-- statement:
--   The Prim Trans construction uses the exists u local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveVectorExtendsHyperbolic.lean#L53-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveVectorExtendsHyperbolic.lean#L53-L91

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_b5.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GermConstantsEqAlongAffineSpaceSquare
import Definitions.hex_fb.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveVectorExtendsHyperbolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimTrans
open GlobalTheory.CompanionTheory.SW.QuasiRefl Matrix

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimTrans.exists_u_local {A : Type} [CommRing A] (σ : A →+* A) {M : ℕ}
    (J Ji : Matrix (Fin M) (Fin M) A) (hJi : J * Ji = 1) (x : Fin (M + 2) → A) (P : Ideal A)
    (hprim : ∃ i, x i ∉ P) :
    ∃ u : Fin M → A, x 1 ∉ P ∨ x 0 + hform σ J u (fun i => x i.succ.succ) ∉ P := by sorry
