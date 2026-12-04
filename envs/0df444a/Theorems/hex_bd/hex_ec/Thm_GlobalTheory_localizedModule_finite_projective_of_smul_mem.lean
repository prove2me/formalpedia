-- Prove2me | Theorems.hex_bd.hex_ec.Thm_GlobalTheory_localizedModule_finite_projective_of_smul_mem
-- name    : GlobalTheory.localizedModule_finite_projective_of_smul_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:54:08.3995+00:00
-- url     : https://prove2.me/theorems/bdecaef7-34e5-5baa-9769-36a1aa76f686
-- title:
--   Global Theory: localized Module finite projective of smul mem
-- statement:
--   The Global Theory construction uses the localized Module finite projective of smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizedLatticeFiniteProjective.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizedLatticeFiniteProjective.lean#L23-L35

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_44.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizedLatticeFiniteProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct GlobalTheory.PerfdLat
open GlobalTheory

theorem GlobalTheory.localizedModule_finite_projective_of_smul_mem
    (A : Type) [CommRing A] (f : A) (h : ℕ) (L : Submodule A (Fin h → A))
    (hL : ∀ x : Fin h → A, f • x ∈ L) :
    Module.Finite (Localization.Away f) (LocalizedModule (Submonoid.powers f) L) ∧
      Module.Projective (Localization.Away f) (LocalizedModule (Submonoid.powers f) L) := by sorry
