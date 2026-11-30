-- Prove2me | Theorems.hex_6d.hex_a2.Thm_GlobalTheory_comap_map_eq_maximalIdeal_of_finite_formallyUnramified
-- name    : GlobalTheory.comap_map_eq_maximalIdeal_of_finite_formallyUnramified
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:24:52.241315+00:00
-- url     : https://prove2.me/theorems/6da24d03-fd88-495a-bbaf-171cefd0119d
-- title:
--   Global Theory: comap map eq maximal Ideal of finite formally Unramified
-- statement:
--   The Global Theory construction uses the comap map eq maximal Ideal of finite formally Unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReducedIdealMapMaximal.lean#L32-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReducedIdealMapMaximal.lean#L32-L58

import Mathlib
import Definitions.hex_0b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReducedIdealMapMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.comap_map_eq_maximalIdeal_of_finite_formallyUnramified {B R : Type} [CommRing B] [CommRing R]
    (ψ : B →+* R) (hf : ψ.Finite) (hu : ψ.FormallyUnramified) (Q : Ideal R) [Q.IsPrime] :
    (Q.comap ψ).map ((algebraMap R (Localization.AtPrime Q)).comp ψ) =
      maximalIdeal (Localization.AtPrime Q) := by sorry
