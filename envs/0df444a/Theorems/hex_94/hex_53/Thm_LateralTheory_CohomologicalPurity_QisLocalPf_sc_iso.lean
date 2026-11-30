-- Prove2me | Theorems.hex_94.hex_53.Thm_LateralTheory_CohomologicalPurity_QisLocalPf_sc_iso
-- name    : LateralTheory.CohomologicalPurity.QisLocalPf.sc_iso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:50:10.484581+00:00
-- url     : https://prove2.me/theorems/945331f5-4bc3-557c-815c-c6149b8cf815
-- title:
--   Qis Local Pf: sc iso
-- statement:
--   The Qis Local Pf construction uses the sc iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafQisLocalPf.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafQisLocalPf.lean#L30-L37

import Definitions.hex_0e.hex_bb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocCutAug
import Definitions.hex_8f.hex_9b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafQisLocalPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.QisLocalPf
variable (R : Type) [CommRing R]

theorem LateralTheory.CohomologicalPurity.QisLocalPf.sc_iso {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂)
    [S₁.HasHomology] [S₂.HasHomology] [(S₁.map F).HasHomology] [(S₂.map F).HasHomology]
    [IsIso (F.map (ShortComplex.homologyMap φ))] :
    IsIso (@ShortComplex.homologyMap _ _ _ (S₁.map F) (S₂.map F) (F.mapShortComplex.map φ) _ _) := by sorry
