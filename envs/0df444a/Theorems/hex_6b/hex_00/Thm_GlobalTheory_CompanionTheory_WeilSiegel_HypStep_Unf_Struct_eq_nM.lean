-- Prove2me | Theorems.hex_6b.hex_00.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_eq_nM
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.eq_nM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:27:37.099435+00:00
-- url     : https://prove2.me/theorems/6b00dde3-89ee-5239-839b-69c23edf8a6a
-- title:
--   Struct: eq n M
-- statement:
--   The Struct construction uses the eq n M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinsetFinTwoEqCases.lean#L352-L388
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinsetFinTwoEqCases.lean#L352-L388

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

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.eq_nM {P : Matrix (Fin (M + 2)) (Fin (M + 2)) A} (hU : cT s P * hypOne J * P = hypOne J)
    (hC : ColE P) (hb : blk P = 1) :
    P = nM s J (fun i => P i.succ.succ 1) (P 0 1) ∧
      P 0 1 + s (P 0 1) + hv s J (fun i => P i.succ.succ 1) (fun i => P i.succ.succ 1) = 0 := by sorry
