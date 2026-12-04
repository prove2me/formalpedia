-- Prove2me | Theorems.hex_59.hex_c7.Thm_GlobalTheory_CompanionTheory_GunrInv_trPair_add_left
-- name    : GlobalTheory.CompanionTheory.GunrInv.trPair_add_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:13:23.133578+00:00
-- url     : https://prove2.me/theorems/59c74063-8744-55a3-91a6-1f88765a517d
-- title:
--   Gunr Inv: tr Pair add left
-- statement:
--   The Gunr Inv construction uses the tr Pair add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralHermitianInvariance.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralHermitianInvariance.lean#L14-L17

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_2d.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralHermitianInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrInv
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen
  PositivityTheory.SiegelWeilFormula.Gunr Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.GunrInv.trPair_add_left (R : Type) [CommRing R] [Algebra F R] {n : ℕ}
    (A B C : Matrix (Fin n) (Fin n) (R ⊗[F] E)) :
    trPair (F := F) (E := E) R (A + B) C = trPair (F := F) (E := E) R A C + trPair (F := F) (E := E) R B C := by sorry
