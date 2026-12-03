-- Prove2me | Theorems.hex_4e.hex_87.Thm_GlobalTheory_HilbAff_pbMap_fst
-- name    : GlobalTheory.HilbAff.pbMap_fst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:31:57.814616+00:00
-- url     : https://prove2.me/theorems/4e878aa8-1d3f-5ca6-abc2-13a359f5b251
-- title:
--   Hilb Aff: pb Map fst
-- statement:
--   The Hilb Aff construction uses the pb Map fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullbackPbMap.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullbackPbMap.lean#L49-L55

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_2e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackPbMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GlobalTheory GlobalTheory.HilbAff
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {r : ℕ}

theorem GlobalTheory.HilbAff.pbMap_fst {T T' : Scheme.{0}} (a : T' ⟶ T) (y : (functor A B r).obj (op T)) :
    pbMap a y ≫ y.2.1.subschemeι ≫ pullback.fst _ y.1 =
      ((functor A B r).map a.op y).2.1.subschemeι ≫ pullback.fst _ ((functor A B r).map a.op y).1 := by sorry
