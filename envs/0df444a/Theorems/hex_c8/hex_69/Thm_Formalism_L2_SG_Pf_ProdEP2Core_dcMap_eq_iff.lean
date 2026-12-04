-- Prove2me | Theorems.hex_c8.hex_69.Thm_Formalism_L2_SG_Pf_ProdEP2Core_dcMap_eq_iff
-- name    : Formalism.L2.SG.Pf.ProdEP2Core.dcMap_eq_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:22:16.31162+00:00
-- url     : https://prove2.me/theorems/c869c898-45a3-57c5-9854-f1829b419240
-- title:
--   Prod EP2 Core: dc Map eq iff
-- statement:
--   The Prod EP2 Core construction uses the dc Map eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IdxRatioConjSub.lean#L70-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IdxRatioConjSub.lean#L70-L83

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
variable {K : Type} [Group K] (A : Subgroup K) (π : K →* A) (H : Subgroup K)

theorem Formalism.L2.SG.Pf.ProdEP2Core.dcMap_eq_iff (k k' : K) :
    dcMap A π H k = dcMap A π H k' ↔ ∃ n ∈ π.ker, ∃ h ∈ H, k' = n * k * h := by sorry
