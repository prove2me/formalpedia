-- Prove2me | Theorems.hex_ac.hex_de.Thm_LateralTheory_KummerTheory_AW_face_sub_mid
-- name    : LateralTheory.KummerTheory.AW.face_sub_mid
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:16:38.533807+00:00
-- url     : https://prove2.me/theorems/acde11fe-fe4a-52f7-a5d9-1c1e3c705ae0
-- title:
--   AW: face sub mid
-- statement:
--   The AW construction uses the face sub mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean#L138-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean#L138-L145

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}

theorem LateralTheory.KummerTheory.AW.face_sub_mid {U : Scheme.{0}} {N : ℕ} (x : Sx E (N + 1) U) (i : Fin (N + 2)) (j l : ℕ) (h : j + l ≤ N)
    (i' : Fin (l + 2)) (hi : (i : ℕ) = j + i') : (x.face i).sub j l h = (x.sub j (l + 1) (by omega)).face i' := by sorry
