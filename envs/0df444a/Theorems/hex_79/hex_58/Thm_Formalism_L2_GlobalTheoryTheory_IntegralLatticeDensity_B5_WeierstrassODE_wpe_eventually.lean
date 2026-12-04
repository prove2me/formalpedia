-- Prove2me | Theorems.hex_79.hex_58.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_WeierstrassODE_wpe_eventually
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.WeierstrassODE.wpe_eventually
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:39:25.385166+00:00
-- url     : https://prove2.me/theorems/79589bcb-a191-579a-b780-f4d41c1d0e72
-- title:
--   Weierstrass ODE: wpe eventually
-- statement:
--   The Weierstrass ODE construction uses the wpe eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/WeierstrassUniqueness/WeierstrassPEventuallyEq.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/WeierstrassUniqueness/WeierstrassPEventuallyEq.lean#L41-L45

import Definitions.hex_1f.hex_57.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_UniqInvOfLat
import Definitions.hex_8f.hex_24.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_WeierstrassPEventuallyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5 Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.WeierstrassODE
open Filter Topology

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.WeierstrassODE.wpe_eventually (L : PeriodPair) :
    ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt (L.weierstrassPExcept 0) (L.derivWeierstrassPExcept 0 z) z ∧
      (z ≠ 0 → z ∉ L.lattice) := by sorry
