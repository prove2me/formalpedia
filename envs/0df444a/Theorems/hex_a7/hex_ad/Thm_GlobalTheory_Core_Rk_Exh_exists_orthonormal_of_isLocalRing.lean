-- Prove2me | Theorems.hex_a7.hex_ad.Thm_GlobalTheory_Core_Rk_Exh_exists_orthonormal_of_isLocalRing
-- name    : GlobalTheory.Core.Rk.Exh.exists_orthonormal_of_isLocalRing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:56:31.188653+00:00
-- url     : https://prove2.me/theorems/a7ad31f4-c923-5cb1-9081-625f474f1307
-- title:
--   Exh: exists orthonormal of is Local Ring
-- statement:
--   The Exh construction uses the exists orthonormal of is Local Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsOrthonormalBasisUnimodularHermitianLocalRi.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsOrthonormalBasisUnimodularHermitianLocalRi.lean#L9-L27

import Mathlib
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqTransposeMulMapOfIdempotent
import Definitions.hex_56.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthonormalBasisUnimodularHermitianLocalRi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.Exh

theorem GlobalTheory.Core.Rk.Exh.exists_orthonormal_of_isLocalRing (O : Type) [CommRing O] [IsLocalRing O] (s : O →+* O)
    (hs : ∀ x, s (s x) = x) (hτ : ∃ τ : O, τ + s τ = 1)
    (hn : ∀ u : O, IsUnit u → s u = u → ∃ x : O, s x * x = u)
    (n : ℕ) (Q : Matrix (Fin n) (Fin n) O) (hQ : Formalism.UG.cT s Q = Q) (hu : IsUnit Q) :
    ∃ a : GL (Fin n) O, Formalism.UG.cT s a.1 * Q * a.1 = 1 := by sorry
