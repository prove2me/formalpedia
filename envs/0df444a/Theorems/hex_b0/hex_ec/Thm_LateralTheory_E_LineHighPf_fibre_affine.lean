-- Prove2me | Theorems.hex_b0.hex_ec.Thm_LateralTheory_E_LineHighPf_fibre_affine
-- name    : LateralTheory.E.LineHighPf.fibre_affine
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:48:13.639898+00:00
-- url     : https://prove2.me/theorems/b0ecf442-173a-5a81-998b-c9f0973fafe3
-- title:
--   Line High Pf: fibre affine
-- statement:
--   The Line High Pf construction uses the fibre affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHighPf.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHighPf.lean#L54-L59

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_b1.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_LineHighPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LineHighPf
open LateralTheory.E.t_E2Cut

theorem LateralTheory.E.LineHighPf.fibre_affine (A B : Type) [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B] :
    Nonempty (pullback (Spec.map (CommRingCat.ofHom (algebraMap A B))) (cpt A) ≅
      Spec (CommRingCat.of (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B)))) := by sorry
