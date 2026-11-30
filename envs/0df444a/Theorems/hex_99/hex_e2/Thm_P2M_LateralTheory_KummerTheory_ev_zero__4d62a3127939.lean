-- Prove2me | Theorems.hex_99.hex_e2.Thm_P2M_LateralTheory_KummerTheory_ev_zero__4d62a3127939
-- name    : P2M_LateralTheory_KummerTheory_ev_zero__4d62a3127939
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:34:11.208789+00:00
-- url     : https://prove2.me/theorems/99e28849-57f8-5104-9b9f-fecc6c1c9f70
-- title:
--   P2 M Lateral Theory Kummer Theory ev zero  4d62a3127939: P2 M Lateral Theory Kummer Theory ev zero  4d62a3127939
-- statement:
--   The P2 M Lateral Theory Kummer Theory ev zero  4d62a3127939 construction uses the P2 M Lateral Theory Kummer Theory ev zero  4d62a3127939 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictNormalPf.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictNormalPf.lean#L38-L39

import Definitions.hex_e7.hex_47.Def_Development_EtaleCohomology_KummerTheory_DictPfEv
import Definitions.hex_0a.hex_48.Def_Development_EtaleCohomology_KummerTheory_DictNormalPf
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
open LateralTheory LateralTheory.KummerTheory

theorem P2M_LateralTheory_KummerTheory_ev_zero__4d62a3127939 (R : Type) [CommRing R] {E : Spc} {I : Cx R} {n : ℤ} p s h U x :
    ev (0 : Cochain ((chains R).obj E) I n) p s h U x = 0 := by sorry

alias «LateralTheory».«KummerTheory».«ev_zero'» := P2M_LateralTheory_KummerTheory_ev_zero__4d62a3127939
