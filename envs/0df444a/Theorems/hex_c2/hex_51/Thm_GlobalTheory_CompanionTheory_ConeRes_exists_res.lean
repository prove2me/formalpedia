-- Prove2me | Theorems.hex_c2.hex_51.Thm_GlobalTheory_CompanionTheory_ConeRes_exists_res
-- name    : GlobalTheory.CompanionTheory.ConeRes.exists_res
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:51:06.572592+00:00
-- url     : https://prove2.me/theorems/c251b54d-03ff-49bd-bfed-24af85b98492
-- title:
--   Cone Res: exists res
-- statement:
--   The Cone Res construction uses the exists res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaurentPartialDerivationUnique.lean#L90-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaurentPartialDerivationUnique.lean#L90-L99

import Mathlib
import Definitions.hex_6e.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaurentPartialDerivationUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeRes
open AddMonoidAlgebra
variable {K : Type} [Field K] {d : ℕ}

theorem GlobalTheory.CompanionTheory.ConeRes.exists_res (K : Type) [Field K] (d : ℕ) :
    ∃ res : AddMonoidAlgebra K (Fin d →₀ ℤ) →ₗ[K] K,
      (∀ (m : Fin d →₀ ℤ) (c : K), res (AddMonoidAlgebra.single m c) =
        if m = -(∑ j : Fin d, Finsupp.single j 1) then c else 0) ∧
      ∀ (k : Fin d) (D : Derivation K (AddMonoidAlgebra K (Fin d →₀ ℤ))
          (AddMonoidAlgebra K (Fin d →₀ ℤ))),
        (∀ j : Fin d, D (AddMonoidAlgebra.single (Finsupp.single j 1) 1) =
          if j = k then 1 else 0) →
        ∀ a : AddMonoidAlgebra K (Fin d →₀ ℤ), res (D a) = 0 := by sorry
