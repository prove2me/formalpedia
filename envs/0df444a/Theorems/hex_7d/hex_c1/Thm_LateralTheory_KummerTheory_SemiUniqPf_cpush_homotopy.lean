-- Prove2me | Theorems.hex_7d.hex_c1.Thm_LateralTheory_KummerTheory_SemiUniqPf_cpush_homotopy
-- name    : LateralTheory.KummerTheory.SemiUniqPf.cpush_homotopy
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:33:28.620619+00:00
-- url     : https://prove2.me/theorems/7dc130bc-381e-564e-a0d7-258041e8ed70
-- title:
--   Semi Uniq Pf: cpush homotopy
-- statement:
--   The Semi Uniq Pf construction uses the cpush homotopy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SemiUniqPf.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SemiUniqPf.lean#L8-L16

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_63.hex_b9.Def_Development_EtaleCohomology_KummerTheory_SemiUniqPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.SemiUniqPf

theorem LateralTheory.KummerTheory.SemiUniqPf.cpush_homotopy {R : Type} [CommRing R] (K : Cx R) {I J : Cx R} {f g : I ⟶ J} (ho : Homotopy f g) (n : ℤ)
    (x : CohomologyClass K I n) : cpush K f n x = cpush K g n x := by sorry
