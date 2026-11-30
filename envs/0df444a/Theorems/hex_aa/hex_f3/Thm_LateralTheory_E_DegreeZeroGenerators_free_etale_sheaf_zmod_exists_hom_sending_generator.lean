-- Prove2me | Theorems.hex_aa.hex_f3.Thm_LateralTheory_E_DegreeZeroGenerators_free_etale_sheaf_zmod_exists_hom_sending_generator
-- name    : LateralTheory.E.DegreeZeroGenerators.free_etale_sheaf_zmod_exists_hom_sending_generator
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:01:28.803767+00:00
-- url     : https://prove2.me/theorems/aaf3e507-fbc6-5c8a-a834-32e3cb4380e8
-- title:
--   Degree Zero Generators: free etale sheaf zmod exists hom sending generator
-- statement:
--   The Degree Zero Generators construction uses the free etale sheaf zmod exists hom sending generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DegreeZeroGenerators.lean#L37-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DegreeZeroGenerators.lean#L37-L60

import Definitions.hex_ec.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_ZeroSheafMaps_EtaleSheafMapZeroOfLocallyZeroOnFreeSheafGenerat
import Definitions.hex_6b.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_DegreeZeroGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.DegreeZeroGenerators
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafShMapZeroPf LateralTheory.E.LeafShMapZeroPf.Gen

theorem LateralTheory.E.DegreeZeroGenerators.free_etale_sheaf_zmod_exists_hom_sending_generator {B : Scheme.{0}} {q : ℕ} (H : SShv B q) (U : B.Etale) (x : H.obj.obj (op U)) :
    ∃ t : (F0 B q).obj U ⟶ H, t.hom.app (op U) (gen U) = x := by sorry
