-- Prove2me | Theorems.hex_65.hex_66.Thm_Formalism_L2_SG_Pf_ProdEP2Core_idxRatio_conj_sub
-- name    : Formalism.L2.SG.Pf.ProdEP2Core.idxRatio_conj_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:45:10.944649+00:00
-- url     : https://prove2.me/theorems/6566ace8-a9c5-56de-a156-ca0a18f0a002
-- title:
--   Prod EP2 Core: idx Ratio conj sub
-- statement:
--   The Prod EP2 Core construction uses the idx Ratio conj sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IdxRatioConjSub.lean#L41-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IdxRatioConjSub.lean#L41-L55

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

theorem Formalism.L2.SG.Pf.ProdEP2Core.idxRatio_conj_sub (A B B' : Subgroup G) (s : G) (hBA : B ≤ A) (hAB' : A ≤ B') (hs : s ∈ B')
    (hfin : B.relIndex B' ≠ 0) : IdxRatio A (cj s B) = (B.relIndex A : ℝ) := by sorry
