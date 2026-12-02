-- Prove2me | Theorems.hex_51.hex_d6.Thm_P2M_GlobalTheory_HalfMax_c_pos__76d28d486147
-- name    : P2M_GlobalTheory_HalfMax_c_pos__76d28d486147
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:37:54.407323+00:00
-- url     : https://prove2.me/theorems/51d689cf-f8ea-5397-8a8a-0a0c5f7ebedb
-- title:
--   P2 M Global Theory Half Max c pos  76d28d486147: P2 M Global Theory Half Max c pos  76d28d486147
-- statement:
--   The P2 M Global Theory Half Max c pos  76d28d486147 construction uses the P2 M Global Theory Half Max c pos  76d28d486147 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPosLowerBoundNearMax.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPosLowerBoundNearMax.lean#L15-L19

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_60.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodicSchwarzLemma
import Definitions.hex_76.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaximumBoundField
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPosLowerBoundNearMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex Filter ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate Topology Real
open GlobalTheory
open GlobalTheory.HalfMax
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem P2M_GlobalTheory_HalfMax_c_pos__76d28d486147 (X : Data E r) (τ : X.Ψ) : 0 < X.c τ := by sorry

alias «GlobalTheory».«HalfMax».«c_pos'» := P2M_GlobalTheory_HalfMax_c_pos__76d28d486147
