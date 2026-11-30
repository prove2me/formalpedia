-- Prove2me | Theorems.hex_c4.hex_35.Thm_GlobalTheory_Semicont_preservesRightHomologyOf_of_comp_comp_eq
-- name    : GlobalTheory.Semicont.preservesRightHomologyOf_of_comp_comp_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:49:59.822226+00:00
-- url     : https://prove2.me/theorems/c435b8fc-c26a-57d4-8430-02b0b2cc61f8
-- title:
--   Semicont: preserves Right Homology Of of comp comp eq
-- statement:
--   The Semicont construction uses the preserves Right Homology Of of comp comp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L414-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L414-L421

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open GlobalTheory.Semicont
open CategoryTheory Limits
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive]

theorem GlobalTheory.Semicont.preservesRightHomologyOf_of_comp_comp_eq (S : ShortComplex C) (u : S.X₂ ⟶ S.X₁)
    (hu : S.f ≫ u ≫ S.f = S.f) (s : S.X₃ ⟶ S.X₂) (hs : S.g ≫ s ≫ S.g = S.g) :
    F.PreservesRightHomologyOf S := by sorry
