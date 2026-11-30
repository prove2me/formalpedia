-- Prove2me | Theorems.hex_d5.hex_1c.Thm_P2M_LateralTheory_EWeil_EmptyVan__sec_subsingleton_b5f9c9dff065
-- name    : P2M_LateralTheory_EWeil_EmptyVan__sec_subsingleton_b5f9c9dff065
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:35:20.143801+00:00
-- url     : https://prove2.me/theorems/d51c6083-07d3-5d62-bbb2-4993d33b283d
-- title:
--   P2 M Lateral Theory EWeil Empty Van  sec subsingleton b5f9c9dff065: P2 M Lateral Theory EWeil Empty Van  sec subsingleton b5f9c9dff065
-- statement:
--   The P2 M Lateral Theory EWeil Empty Van  sec subsingleton b5f9c9dff065 construction uses the P2 M Lateral Theory EWeil Empty Van  sec subsingleton b5f9c9dff065 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/EmptyVan2.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/EmptyVan2.lean#L11-L15

import Definitions.hex_0c.hex_1c.Def_Development_EtaleCohomology_WeilConjectures_PurityCut
import Definitions.hex_e8.hex_ca.Def_Development_EtaleCohomology_WeilConjectures_EmptyVan2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.EmptyVan₂

theorem P2M_LateralTheory_EWeil_EmptyVan__sec_subsingleton_b5f9c9dff065 {R : Type} [CommRing R] (G : Shv R) {U : Scheme.{0}} (f : U ⟶ ⊥_ Scheme.{0}) :
    Subsingleton (G.obj.obj (op U)) := by sorry

alias «LateralTheory».«EWeil».«EmptyVan₂».«sec_subsingleton» := P2M_LateralTheory_EWeil_EmptyVan__sec_subsingleton_b5f9c9dff065
