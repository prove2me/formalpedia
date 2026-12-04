-- Prove2me | Theorems.hex_98.hex_92.Thm_Formalism_L2_SG_Pf_ProdEP2Core_mem_cj
-- name    : Formalism.L2.SG.Pf.ProdEP2Core.mem_cj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:41:26.529971+00:00
-- url     : https://prove2.me/theorems/9892629b-3bb4-50f3-a68b-1607a9636854
-- title:
--   Prod EP2 Core: mem cj
-- statement:
--   The Prod EP2 Core construction uses the mem cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IdxRatioConjSub.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IdxRatioConjSub.lean#L16-L22

import Mathlib
import Definitions.hex_c5.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_IdxCocycle
import Definitions.hex_b5.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEP2Core
open Formalism.L2.SG.Pf.IndexCocycleOrbits
variable {G : Type} [Group G]

theorem Formalism.L2.SG.Pf.ProdEP2Core.mem_cj {s : G} {X : Subgroup G} {g : G} : g ∈ cj s X ↔ s * g * s⁻¹ ∈ X := by sorry
