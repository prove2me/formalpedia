-- Prove2me | Theorems.hex_a5.hex_0f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_WeierstrassODE_hasDerivAt_wpe
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.WeierstrassODE.hasDerivAt_wpe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:12:49.956585+00:00
-- url     : https://prove2.me/theorems/a50f6562-7438-53ee-a323-cd2d9fcb34a6
-- title:
--   Weierstrass ODE: has Deriv At wpe
-- statement:
--   The Weierstrass ODE construction uses the has Deriv At wpe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/WeierstrassUniqueness/WeierstrassPEventuallyEq.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/WeierstrassUniqueness/WeierstrassPEventuallyEq.lean#L36-L39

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.WeierstrassODE.hasDerivAt_wpe (L : PeriodPair) {z : ℂ} (hz : z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ) :
    HasDerivAt (L.weierstrassPExcept 0) (L.derivWeierstrassPExcept 0 z) z := by sorry
