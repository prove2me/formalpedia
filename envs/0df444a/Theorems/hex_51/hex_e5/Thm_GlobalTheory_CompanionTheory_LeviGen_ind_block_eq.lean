-- Prove2me | Theorems.hex_51.hex_e5.Thm_GlobalTheory_CompanionTheory_LeviGen_ind_block_eq
-- name    : GlobalTheory.CompanionTheory.LeviGen.ind_block_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:01:32.940311+00:00
-- url     : https://prove2.me/theorems/51e589bf-ee80-51f8-90de-92e7daefcab0
-- title:
--   Levi Gen: ind block eq
-- statement:
--   The Levi Gen construction uses the ind block eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicHaarFiniteInfiniteProduct.lean#L7-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicHaarFiniteInfiniteProduct.lean#L7-L21

import Mathlib
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Definitions.hex_1a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicHaarFiniteInfiniteProduct
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart

theorem GlobalTheory.CompanionTheory.LeviGen.ind_block_eq {A : Type} [CommRing A] {r : ℕ} (T : Finset (Fin r)) (k : Fin r) :
    (ind (block T k) : Fin r → A) = ind {i | i ≤ k} - ind {i | i ≤ k} * ind (upTo (T.filter (· < k))) := by sorry
