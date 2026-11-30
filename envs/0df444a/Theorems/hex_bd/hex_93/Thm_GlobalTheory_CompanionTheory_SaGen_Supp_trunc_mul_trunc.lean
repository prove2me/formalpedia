-- Prove2me | Theorems.hex_bd.hex_93.Thm_GlobalTheory_CompanionTheory_SaGen_Supp_trunc_mul_trunc
-- name    : GlobalTheory.CompanionTheory.SaGen.Supp.trunc_mul_trunc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:17:36.852264+00:00
-- url     : https://prove2.me/theorems/bd93ecc8-9e3f-597b-b9e8-f2b808b427bc
-- title:
--   Supp: trunc mul trunc
-- statement:
--   The Supp construction uses the trunc mul trunc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpecialUnitarySupportProduct.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpecialUnitarySupportProduct.lean#L19-L28

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
import Definitions.hex_4b.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialUnitarySupportProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.Supp
open GlobalTheory.CompanionTheory.Sa2Prod
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CompanionTheory.SaGen.Supp.trunc_mul_trunc {c d : R} (h : c * d = 0) {A : Matrix n n R} (hA : (c + d) • (A - 1) = A - 1) :
    trunc c A * trunc d A = A := by sorry
