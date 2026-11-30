-- Prove2me | Theorems.hex_66.hex_80.Thm_P2M_LateralTheory_KummerTheory_ev_sub__f49860fe2745
-- name    : P2M_LateralTheory_KummerTheory_ev_sub__f49860fe2745
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:34:10.181135+00:00
-- url     : https://prove2.me/theorems/66808ee0-1c5e-5ae2-b1e1-e9336cf8c8c7
-- title:
--   P2 M Lateral Theory Kummer Theory ev sub  f49860fe2745: P2 M Lateral Theory Kummer Theory ev sub  f49860fe2745
-- statement:
--   The P2 M Lateral Theory Kummer Theory ev sub  f49860fe2745 construction uses the P2 M Lateral Theory Kummer Theory ev sub  f49860fe2745 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictNormalPf.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictNormalPf.lean#L41-L43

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

theorem P2M_LateralTheory_KummerTheory_ev_sub__f49860fe2745 (R : Type) [CommRing R] {E : Spc} {I : Cx R} {n : ℤ} (α β : Cochain ((chains R).obj E) I n) p s h U x :
    ev (α - β) p s h U x = ev α p s h U x - ev β p s h U x := by sorry

alias «LateralTheory».«KummerTheory».«ev_sub'» := P2M_LateralTheory_KummerTheory_ev_sub__f49860fe2745
