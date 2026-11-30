-- Prove2me | Theorems.hex_5e.hex_db.Thm_LateralTheory_KummerTheory_DerDictPf_zcomp_ofHom
-- name    : LateralTheory.KummerTheory.DerDictPf.zcomp_ofHom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:51:36.863141+00:00
-- url     : https://prove2.me/theorems/5edb70fc-cd7c-5fb2-bc8c-efcdabfbc6c3
-- title:
--   Der Dict Pf: zcomp of Hom
-- statement:
--   The Der Dict Pf construction uses the zcomp of Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DerDictPf.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DerDictPf.lean#L12-L15

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_aa.hex_3c.Def_Development_EtaleCohomology_KummerTheory_DerDictPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DerDictPf

theorem LateralTheory.KummerTheory.DerDictPf.zcomp_ofHom {C : Type*} [Category C] [Preadditive C] {K L M : CochainComplex C ℤ} {n : ℤ}
    (c : Cocycle K L n) (g : L ⟶ M) : zcomp c (Cocycle.ofHom g) (add_zero n) = c.postcomp g := by sorry
