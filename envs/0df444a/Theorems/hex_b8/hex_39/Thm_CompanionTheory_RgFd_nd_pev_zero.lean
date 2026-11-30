-- Prove2me | Theorems.hex_b8.hex_39.Thm_CompanionTheory_RgFd_nd_pev_zero
-- name    : CompanionTheory.RgFd.nd_pev_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:59:37.214363+00:00
-- url     : https://prove2.me/theorems/b839f731-a09a-5ddd-95e6-605632594c46
-- title:
--   Rg Fd: nd pev zero
-- statement:
--   The Rg Fd construction uses the nd pev zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/FormalDegrees/ArchimedeanFormalDegrees/SignDefiniteness/NormDef.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/FormalDegrees/ArchimedeanFormalDegrees/SignDefiniteness/NormDef.lean#L75-L79

import Definitions.hex_50.hex_86.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_HlamStable
import Definitions.hex_a7.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntMuCD
import Definitions.hex_62.hex_ef.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_RhoNSubNab
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_39.hex_70.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ToMKMulInv
import Definitions.hex_4c.hex_49.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_SignDefiniteness_NormDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem CompanionTheory.RgFd.nd_pev_zero {ε : Fin n → Bool} {s : Bool} (hs : ∀ a, ε a = s) (z : PCoord ε → ℂ) : pev z = 0 := by sorry
