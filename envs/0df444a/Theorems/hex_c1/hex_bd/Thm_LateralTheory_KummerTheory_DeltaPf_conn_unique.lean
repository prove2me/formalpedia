-- Prove2me | Theorems.hex_c1.hex_bd.Thm_LateralTheory_KummerTheory_DeltaPf_conn_unique
-- name    : LateralTheory.KummerTheory.DeltaPf.conn_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:27:08.899244+00:00
-- url     : https://prove2.me/theorems/c1bd4993-7345-59dc-94d7-580a80e3bc9a
-- title:
--   Delta Pf: conn unique
-- statement:
--   The Delta Pf construction uses the conn unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DeltaPf.lean#L101-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DeltaPf.lean#L101-L106

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_91.hex_18.Def_Development_EtaleCohomology_KummerTheory_DeltaPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DeltaPf
open LateralTheory.KummerTheory LateralTheory.KummerTheory.ContCut
variable {R : Type} [CommRing R]
variable {F : Shv R} {W U V X : Scheme.{0}} {a : W ⟶ U} {b : W ⟶ V} {f : U ⟶ X} {g : V ⟶ X} {n : ℤ}

theorem LateralTheory.KummerTheory.DeltaPf.conn_unique (hD : Dict) (hG : Glue) (hF : Flasque) (h : IsMV a b f g) {w x x'}
    (h1 : Conn F a f g n w x) (h2 : Conn F a f g n w x') : x = x' := by sorry
