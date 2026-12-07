-- Prove2me | Theorems.hex_67.hex_4d.Thm_GlobalTheory_CompanionTheory_AdelicColumn_single_vecMul_trGL
-- name    : GlobalTheory.CompanionTheory.AdelicColumn.single_vecMul_trGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:00.999161+00:00
-- url     : https://prove2.me/theorems/674dc55b-34a9-5bbc-91e1-7094b88b37e7
-- title:
--   Adelic Column: single vec Mul tr GL
-- statement:
--   The Adelic Column construction uses the single vec Mul tr GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactAdelicColumnNormLower.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactAdelicColumnNormLower.lean#L23-L27

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_36.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicColumnNormLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicColumn

theorem GlobalTheory.CompanionTheory.AdelicColumn.single_vecMul_trGL {n : ℕ} {R : Type*} [CommRing R] (m : GL (Fin n) R) (j : Fin n) :
    (Pi.single j (1 : R) : Fin n → R) ᵥ* ((trGL m : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      fun i => (m : Matrix (Fin n) (Fin n) R) i j := by sorry
