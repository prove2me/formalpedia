-- Prove2me | Theorems.hex_4b.hex_f7.Thm_GlobalTheory_CompanionTheory_GunrNuBound_bf_add_right
-- name    : GlobalTheory.CompanionTheory.GunrNuBound.bf_add_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:11:11.191157+00:00
-- url     : https://prove2.me/theorems/4bf78c33-d1de-5a5a-a4c9-022ae8438954
-- title:
--   Gunr Nu Bound: bf add right
-- statement:
--   The Gunr Nu Bound construction uses the bf add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityBoundUnramified.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityBoundUnramified.lean#L39-L41

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_48.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardHermitianMatricesModPow
import Definitions.hex_58.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityBoundUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.PfSWUS.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrNuBound
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.GunrNuBound.bf_add_right (σ : R →+* R) {n : ℕ} (H : Matrix (Fin n) (Fin n) R) (w z z' : Fin n → R) :
    bf σ H w (z + z') = bf σ H w z + bf σ H w z' := by sorry
