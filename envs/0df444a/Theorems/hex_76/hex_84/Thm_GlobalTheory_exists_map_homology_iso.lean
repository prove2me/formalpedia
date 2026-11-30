-- Prove2me | Theorems.hex_76.hex_84.Thm_GlobalTheory_exists_map_homology_iso
-- name    : GlobalTheory.exists_map_homology_iso
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:37:33.352771+00:00
-- url     : https://prove2.me/theorems/7684d0c2-3168-53fd-af2d-e4f6fe9dc96c
-- title:
--   Global Theory: exists map homology iso
-- statement:
--   The Global Theory construction uses the exists map homology iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L592-L603
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L592-L603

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
open CategoryTheory Limits Semicont
universe v u w
variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}

theorem GlobalTheory.exists_map_homology_iso {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] (K : HomologicalComplex C c) (i : ι)
    [F.PreservesLeftHomologyOf (K.sc i)] :
    ∃ e : F.obj (K.homology i) ≅ ((F.mapHomologicalComplex c).obj K).homology i,
      F.map (K.homologyπ i) ≫ e.hom =
        ((F.mapHomologicalComplex c).obj K).liftCycles (F.map (K.iCycles i)) (c.next i) rfl
          (map_iCycles_d F K i _) ≫ ((F.mapHomologicalComplex c).obj K).homologyπ i := by sorry
