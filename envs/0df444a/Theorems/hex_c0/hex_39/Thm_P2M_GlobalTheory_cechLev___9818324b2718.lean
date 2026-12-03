-- Prove2me | Theorems.hex_c0.hex_39.Thm_P2M_GlobalTheory_cechLev___9818324b2718
-- name    : P2M_GlobalTheory_cechLev___9818324b2718
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T23:46:01.581683+00:00
-- url     : https://prove2.me/theorems/c039df6d-3155-5c7e-86e4-d1d5df19ca7d
-- title:
--   P2 M Global Theory cech Lev   9818324b2718: P2 M Global Theory cech Lev   9818324b2718
-- statement:
--   The P2 M Global Theory cech Lev   9818324b2718 construction uses the P2 M Global Theory cech Lev   9818324b2718 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechNerveLevelPreservesCofilteredLimit.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechNerveLevelPreservesCofilteredLimit.lean#L7-L11

import Mathlib
import Definitions.hex_07.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingCocone
import Definitions.hex_2d.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechNerveLevelPreservesCofilteredLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory

theorem P2M_GlobalTheory_cechLev___9818324b2718 {f g : Arrow PSh} (F : f ⟶ g) (k : SimplexCategoryᵒᵖ) (j : Fin (k.unop.len + 1)) :
    ((evaluation _ PSh).obj k).map (Arrow.mapCechNerve F) ≫ WidePullback.π (fun _ => g.hom) j =
      WidePullback.π (fun _ => f.hom) j ≫ F.left := by sorry

alias «GlobalTheory».«cechLev_π» := P2M_GlobalTheory_cechLev___9818324b2718
