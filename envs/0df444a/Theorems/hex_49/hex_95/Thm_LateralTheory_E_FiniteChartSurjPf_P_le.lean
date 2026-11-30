-- Prove2me | Theorems.hex_49.hex_95.Thm_LateralTheory_E_FiniteChartSurjPf_P_le
-- name    : LateralTheory.E.FiniteChartSurjPf.P_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:31:31.381753+00:00
-- url     : https://prove2.me/theorems/4995be84-0c4e-53e0-a158-5e9a3c984095
-- title:
--   Finite Chart Surj Pf: P le
-- statement:
--   The Finite Chart Surj Pf construction uses the P le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiniteChartSurjPf.lean#L47-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiniteChartSurjPf.lean#L47-L96

import Definitions.hex_02.hex_e7.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts_EtaleSurjectiveChartOfFiniteChartSurj
import Definitions.hex_bf.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_FiniteChartSurjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.FiniteChartSurjPf
open LateralTheory.E.LSurjChartPf

theorem LateralTheory.E.FiniteChartSurjPf.P_le {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A'] (I : Ideal A) (φ : A' →ₐ[A] A ⧸ I)
    (S : Subalgebra A A') (r : S) (hr : IsUnit (φ r.1)) (hb : ∀ x : A', ∃ m : ℕ, r.1 ^ m * x ∈ S)
    (hK : RingHom.ker φ ≤ RingHom.ker φ ^ 2 ⊔ I.map (algebraMap A A')) :
    RingHom.ker (φ.comp S.val) ≤ RingHom.ker (φ.comp S.val) ^ 2 ⊔ I.map (algebraMap A S) := by sorry
