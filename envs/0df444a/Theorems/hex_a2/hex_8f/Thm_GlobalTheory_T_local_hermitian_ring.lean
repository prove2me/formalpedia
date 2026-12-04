-- Prove2me | Theorems.hex_a2.hex_8f.Thm_GlobalTheory_T_local_hermitian_ring
-- name    : GlobalTheory.T.local_hermitian_ring
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:04:14.682834+00:00
-- url     : https://prove2.me/theorems/a28f9938-319c-5e7b-93b0-8ebe3cee5972
-- title:
--   T: local hermitian ring
-- statement:
--   The T construction uses the local hermitian ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHermitianRingStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHermitianRingStatement.lean#L8-L9

import Mathlib
import Definitions.hex_13.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianRing
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_d3.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianRingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_hermitian_ring : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}, IsCMExt F E σ → ∀ (v : HeightOneSpectrum (𝓞 F)), IsHermRing (sigR (Fv F v) σ) (intLoc F E v) := by sorry
