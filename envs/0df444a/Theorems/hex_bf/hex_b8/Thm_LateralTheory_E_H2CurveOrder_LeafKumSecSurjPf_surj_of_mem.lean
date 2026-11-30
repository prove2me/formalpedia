-- Prove2me | Theorems.hex_bf.hex_b8.Thm_LateralTheory_E_H2CurveOrder_LeafKumSecSurjPf_surj_of_mem
-- name    : LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf.surj_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:40:56.169422+00:00
-- url     : https://prove2.me/theorems/bfb8e8c5-f6d6-50ce-8925-b1765e65a52f
-- title:
--   Leaf Kum Sec Surj Pf: surj of mem
-- statement:
--   The Leaf Kum Sec Surj Pf construction uses the surj of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumSecSurjPf.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumSecSurjPf.lean#L8-L38

import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
import Definitions.hex_97.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSecSurjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf LateralTheory.E.H2CurveOrder.KummerH0Surjection
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf

theorem LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf.surj_of_mem {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) [Mono φ] {U : Scheme.{0}}
    (s : Sec G U) (hs : Presheaf.imageSieve φ.hom s ∈ Scheme.etaleTopology U) :
    ∃ t : Sec F U, Sec.map φ t = s := by sorry
