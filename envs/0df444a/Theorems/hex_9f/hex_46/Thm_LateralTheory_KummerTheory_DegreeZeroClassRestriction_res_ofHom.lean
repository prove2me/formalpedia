-- Prove2me | Theorems.hex_9f.hex_46.Thm_LateralTheory_KummerTheory_DegreeZeroClassRestriction_res_ofHom
-- name    : LateralTheory.KummerTheory.DegreeZeroClassRestriction.res_ofHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:29:13.016509+00:00
-- url     : https://prove2.me/theorems/9f4674e5-d29d-5b00-bcc7-63b5d4e182b1
-- title:
--   Degree Zero Class Restriction: res of Hom
-- statement:
--   The Degree Zero Class Restriction construction uses the res of Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ResNegZero.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ResNegZero.lean#L21-L23

import Definitions.hex_7e.hex_bd.Def_Development_EtaleCohomology_KummerTheory_EtaleKummerDegreeZeroCohomologyOfTwistSectionCla
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_a1.hex_46.Def_Development_EtaleCohomology_KummerTheory_ResNegZero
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DegreeZeroClassRestriction

theorem LateralTheory.KummerTheory.DegreeZeroClassRestriction.res_ofHom {X U : Scheme.{0}} (x : Sx (sch.obj X) 0 U) : Sx.res (asHom x) (ofHom (𝟙 X)) = x := by sorry
