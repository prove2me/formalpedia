-- Prove2me | Theorems.hex_98.hex_cb.Thm_LateralTheory_E_ChartAcycPf_fib_iso_quot
-- name    : LateralTheory.E.ChartAcycPf.fib_iso_quot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:53:55.295466+00:00
-- url     : https://prove2.me/theorems/98cb730b-a10d-51a3-ac96-9685d0a2f7df
-- title:
--   Chart Acyc Pf: fib iso quot
-- statement:
--   The Chart Acyc Pf construction uses the fib iso quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartAcycPf.lean#L28-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartAcycPf.lean#L28-L43

import Definitions.hex_49.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LineOneCut
import Definitions.hex_dd.hex_85.Def_Development_EtaleCohomology_EtaleSheaves_ChartAcycPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.LineOneCut
open LateralTheory LateralTheory.E LateralTheory.E.ChartAcycPf

theorem LateralTheory.E.ChartAcycPf.fib_iso_quot {A : Type} [CommRing A] [IsLocalRing A] {U : Scheme.{0}} [IsAffine U]
    (f : U ⟶ Spec (CommRingCat.of A)) :
    ∃ (φ : A →+* Γ(U, ⊤)), Nonempty (fib f ≅ Spec (CommRingCat.of
      (Γ(U, ⊤) ⧸ (IsLocalRing.maximalIdeal A).map φ))) := by sorry
