-- Prove2me | Theorems.hex_c1.hex_9c.Thm_GlobalTheory_FiniteColim_bcPres_map
-- name    : GlobalTheory.FiniteColim.bcPres_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:08.739126+00:00
-- url     : https://prove2.me/theorems/c19cef2b-5422-56ba-8578-4404e62165ab
-- title:
--   Finite Colim: bc Pres map
-- statement:
--   The Finite Colim construction uses the bc Pres map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyFiniteBaseChangeFilteredColimit.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyFiniteBaseChangeFilteredColimit.lean#L17-L25

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_fc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FiniteColim
open MvPolynomial
variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]

theorem GlobalTheory.FiniteColim.bcPres_map {n : ℕ} (φ : MvPolynomial (Fin n) R →ₐ[R] A) (P : MvPolynomial (Fin n) R) :
    bcPres (S := S) φ (MvPolynomial.map (algebraMap R S) P) = (1 : S) ⊗ₜ[R] φ P := by sorry
