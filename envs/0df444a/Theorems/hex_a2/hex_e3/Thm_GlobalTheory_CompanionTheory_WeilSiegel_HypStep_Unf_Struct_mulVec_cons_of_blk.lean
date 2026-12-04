-- Prove2me | Theorems.hex_a2.hex_e3.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_mulVec_cons_of_blk
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.mulVec_cons_of_blk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:28:33.848416+00:00
-- url     : https://prove2.me/theorems/a2e3f436-0221-5235-9430-3805861952a0
-- title:
--   Struct: mul Vec cons of blk
-- statement:
--   The Struct construction uses the mul Vec cons of blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinsetFinTwoEqCases.lean#L428-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinsetFinTwoEqCases.lean#L428-L440

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactRepresentatives
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_e2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetFinTwoEqCases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
variable {A : Type} [CommRing A] {M : ℕ}
variable {s : A →+* A} {J : Matrix (Fin M) (Fin M) A}
variable {k : ℕ}

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.mulVec_cons_of_blk {P : Matrix (Fin (M + 2)) (Fin (M + 2)) A}
    (h00 : P 0 0 = 1) (h10 : P 1 0 = 0) (hr0 : ∀ i : Fin M, P i.succ.succ 0 = 0)
    (h1r : ∀ j : Fin M, P 1 j.succ.succ = 0) (hb : blk P = 1) (x : A) (v : Fin M → A) :
    P *ᵥ (Fin.cons x (Fin.cons 0 v) : Fin (M + 2) → A) =
      Fin.cons (x + topRow P v) (Fin.cons 0 v) := by sorry
