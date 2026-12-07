-- Prove2me | Theorems.hex_ca.hex_45.Thm_DiscreteGroups_sglob_DzType_Rt_le_of_sigmaEquiv
-- name    : DiscreteGroups.sglob.DzType.Rt.le_of_sigmaEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:58:24.147008+00:00
-- url     : https://prove2.me/theorems/ca45de3a-e5e4-58a6-973c-e6232b9e676a
-- title:
--   Rt: le of sigma Equiv
-- statement:
--   The Rt construction uses the le of sigma Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RegularLocalOfDepthZero.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RegularLocalOfDepthZero.lean#L10-L12

import Mathlib
import Definitions.hex_b4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RegularLocalOfDepthZero
import Definitions.hex_b4.hex_3e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzBigDef
import Definitions.hex_25.hex_76.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRankBound
import Definitions.hex_a3.hex_70.Def_Development_DiscreteGroups_GlobalIrreducibility_RegularLocalOfDepthZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Rt

theorem DiscreteGroups.sglob.DzType.Rt.le_of_sigmaEquiv {s n : ℕ} {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin n) (a : Fin s) : d a ≤ n := by sorry
