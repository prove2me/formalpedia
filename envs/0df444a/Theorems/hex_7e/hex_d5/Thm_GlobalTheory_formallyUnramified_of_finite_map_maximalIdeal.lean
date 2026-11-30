-- Prove2me | Theorems.hex_7e.hex_d5.Thm_GlobalTheory_formallyUnramified_of_finite_map_maximalIdeal
-- name    : GlobalTheory.formallyUnramified_of_finite_map_maximalIdeal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:28:06.766919+00:00
-- url     : https://prove2.me/theorems/7ed567e7-3cd9-5427-91cc-be9853d25c8e
-- title:
--   Global Theory: formally Unramified of finite map maximal Ideal
-- statement:
--   The Global Theory construction uses the formally Unramified of finite map maximal Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FormallyUnramifiedOfResidue.lean#L6-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FormallyUnramifiedOfResidue.lean#L6-L27

import Mathlib
import Definitions.hex_ef.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedOfResidue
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

theorem GlobalTheory.formallyUnramified_of_finite_map_maximalIdeal
    {A B R : Type} [CommRing A] [CommRing B] [IsLocalRing B] [CommRing R] [IsLocalRing R]
    (ι : A →+* B) (ψ : B →+* R) (hψ : ψ.Finite) (hm : (maximalIdeal B).map ψ = maximalIdeal R)
    (hu : ((residue R).comp (ψ.comp ι)).FormallyUnramified) : ψ.FormallyUnramified := by sorry
