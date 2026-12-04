-- Prove2me | Theorems.hex_cd.hex_0e.Thm_GlobalTheory_CompanionTheory_PrimeRing_StdChain_word_left
-- name    : GlobalTheory.CompanionTheory.PrimeRing.StdChain.word_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:22:50.182389+00:00
-- url     : https://prove2.me/theorems/cd0e7c44-adef-55ec-9d41-5b688d203979
-- title:
--   Std Chain: word left
-- statement:
--   The Std Chain construction uses the word left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NoOrthogonalIdempotents.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NoOrthogonalIdempotents.lean#L12-L24

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_b4.hex_d3.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinOfPI
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_68.hex_b7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NoOrthogonalIdempotents
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil


set_option autoImplicit false
open CompanionTheory.D.gk.admitted (stdPoly word word_nil word_cons)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimeRing GlobalTheory.CompanionTheory.PrimeRing.StdChain
variable {R : Type} [Ring R]

theorem GlobalTheory.CompanionTheory.PrimeRing.StdChain.word_left (E : R) (m : ℕ) (q x : ℕ → R) (hE : ∀ i ≤ m, E * q i = q i) (hid : q m * q m = q m)
    (hx : ∀ i < m, q i * x i = x i) (n k : ℕ) (hk : k + n = m) :
    q k * (word E ((List.range' k n).map x) * q m) = word E ((List.range' k n).map x) * q m := by sorry
