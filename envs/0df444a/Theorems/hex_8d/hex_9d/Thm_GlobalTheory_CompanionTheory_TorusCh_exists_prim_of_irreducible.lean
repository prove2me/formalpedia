-- Prove2me | Theorems.hex_8d.hex_9d.Thm_GlobalTheory_CompanionTheory_TorusCh_exists_prim_of_irreducible
-- name    : GlobalTheory.CompanionTheory.TorusCh.exists_prim_of_irreducible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:29:36.915947+00:00
-- url     : https://prove2.me/theorems/8d9d9cd2-5e2f-52ed-b71d-2e3e57127597
-- title:
--   Torus Ch: exists prim of irreducible
-- statement:
--   The Torus Ch construction uses the exists prim of irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPrimitiveIdempotentsSeparating.lean#L39-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPrimitiveIdempotentsSeparating.lean#L39-L67

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_55.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveIdempotentsSeparating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh

theorem GlobalTheory.CompanionTheory.TorusCh.exists_prim_of_irreducible {K : Type} [Field K] {n : ℕ}
    (γ : Matrix (Fin n) (Fin n) K) (hs : γ.charpoly.Separable) {p : K[X]} (hp : Irreducible p)
    (hpc : p ∣ γ.charpoly) :
    ∃ e, IsPrim γ e ∧ ∃ f : K[X], e = aeval γ f ∧ p ∣ 1 - f := by sorry
