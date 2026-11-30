-- Prove2me | Theorems.hex_6e.hex_0f.Thm_LateralTheory_E_FiniteChartSurjPf_ker_le
-- name    : LateralTheory.E.FiniteChartSurjPf.ker_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:31:45.691949+00:00
-- url     : https://prove2.me/theorems/6e0f0fa5-5a1d-56ce-b527-af88bb9b6063
-- title:
--   Finite Chart Surj Pf: ker le
-- statement:
--   The Finite Chart Surj Pf construction uses the ker le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiniteChartSurjPf.lean#L9-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiniteChartSurjPf.lean#L9-L45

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

theorem LateralTheory.E.FiniteChartSurjPf.ker_le {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A'] [Algebra.FormallyUnramified A A']
    (I : Ideal A) (φ : A' →ₐ[A] A ⧸ I) :
    RingHom.ker φ ≤ RingHom.ker φ ^ 2 ⊔ I.map (algebraMap A A') := by sorry
