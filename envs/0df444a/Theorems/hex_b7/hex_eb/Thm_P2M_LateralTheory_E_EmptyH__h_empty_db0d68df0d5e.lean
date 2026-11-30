-- Prove2me | Theorems.hex_b7.hex_eb.Thm_P2M_LateralTheory_E_EmptyH__h_empty_db0d68df0d5e
-- name    : P2M_LateralTheory_E_EmptyH__h_empty_db0d68df0d5e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:03:14.671486+00:00
-- url     : https://prove2.me/theorems/b7eba984-5f64-561c-8988-0c46192586a3
-- title:
--   P2 M Lateral Theory E Empty H  h empty db0d68df0d5e: P2 M Lateral Theory E Empty H  h empty db0d68df0d5e
-- statement:
--   The P2 M Lateral Theory E Empty H  h empty db0d68df0d5e construction uses the P2 M Lateral Theory E Empty H  h empty db0d68df0d5e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmptyH2.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmptyH2.lean#L13-L24

import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
import Definitions.hex_ce.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_EmptyH2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf
open LateralTheory LateralTheory.E LateralTheory.E.EmptyH₂

theorem P2M_LateralTheory_E_EmptyH__h_empty_db0d68df0d5e (hH : Hyp) {R : Type} [CommRing R] (F : Shv R) (Y : Scheme.{0}) [IsEmpty Y] (n : ℤ)
    (x : H R (sch.obj Y) F n) : x = 0 := by sorry

alias «LateralTheory».«E».«EmptyH₂».«h_empty» := P2M_LateralTheory_E_EmptyH__h_empty_db0d68df0d5e
