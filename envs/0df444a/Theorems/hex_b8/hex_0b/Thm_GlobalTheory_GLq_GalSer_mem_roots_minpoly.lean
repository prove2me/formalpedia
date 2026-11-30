-- Prove2me | Theorems.hex_b8.hex_0b.Thm_GlobalTheory_GLq_GalSer_mem_roots_minpoly
-- name    : GlobalTheory.GLq.GalSer.mem_roots_minpoly
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:57:02.454573+00:00
-- url     : https://prove2.me/theorems/b80bf576-62f6-50d9-8522-692ffe95bc27
-- title:
--   Gal Ser: mem roots minpoly
-- statement:
--   The Gal Ser construction uses the mem roots minpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RootsMinpolyPhi.lean#L106-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RootsMinpolyPhi.lean#L106-L113

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_70.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharactersStatement
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsMinpolyPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.GalSer
open Formalism.CyclotomicNorms
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.GalSer.mem_roots_minpoly {x y : Fbar g} :
    y ∈ rootsBar (minpoly (ZMod g) x) ↔ ∃ s : Fbar g ≃ₐ[ZMod g] Fbar g, s x = y := by sorry
