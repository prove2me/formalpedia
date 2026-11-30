-- Prove2me | Theorems.hex_50.hex_8b.Thm_LateralTheory_KummerTheory_DeltaPf_mono_a
-- name    : LateralTheory.KummerTheory.DeltaPf.mono_a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:26:59.34534+00:00
-- url     : https://prove2.me/theorems/508b2789-b941-555f-9c18-4b8982679096
-- title:
--   Delta Pf: mono a
-- statement:
--   The Delta Pf construction uses the mono a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DeltaPf.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DeltaPf.lean#L42-L47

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

theorem LateralTheory.KummerTheory.DeltaPf.mono_a {W U V X : Scheme.{0}} {a : W ⟶ U} {b : W ⟶ V} {f : U ⟶ X} {g : V ⟶ X}
    (h : IsMV a b f g) : Mono a := by sorry
