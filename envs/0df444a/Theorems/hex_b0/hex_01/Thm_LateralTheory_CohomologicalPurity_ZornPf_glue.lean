-- Prove2me | Theorems.hex_b0.hex_01.Thm_LateralTheory_CohomologicalPurity_ZornPf_glue
-- name    : LateralTheory.CohomologicalPurity.ZornPf.glue
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:03.451467+00:00
-- url     : https://prove2.me/theorems/b0017afa-15c5-5333-ac3f-fa29b01ebc4e
-- title:
--   Zorn Pf: glue
-- statement:
--   The Zorn Pf construction uses the glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZornPf.lean#L26-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZornPf.lean#L26-L68

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_e3.hex_b9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafZornPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.ZornPf
open LateralTheory.CohomologicalPurity.Cl

theorem LateralTheory.CohomologicalPurity.ZornPf.glue {R : Type} [CommRing R] (G : Shv R) {X : Scheme.{0}} {A : Type*} (V : A → X.Opens)
    (s : ∀ k, Sec G (V k).toScheme) (hc : ∀ k l, rs inf_le_left (s k) = rs inf_le_right (s l)) :
    ∃ c : Sec G (⨆ k, V k).toScheme, ∀ k, rs (le_iSup V k) c = s k := by sorry
