-- Prove2me | Theorems.hex_5a.hex_c2.Thm_GlobalTheory_Published_CycPerfd_over_refl
-- name    : GlobalTheory.Published.CycPerfd.over_refl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:14:31.695652+00:00
-- url     : https://prove2.me/theorems/5ac2881f-e47f-5417-be5a-1c670a803d45
-- title:
--   Cyc Perfd: over refl
-- statement:
--   The Cyc Perfd construction uses the over refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/PrismaticDieudonnePerfd.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/PrismaticDieudonnePerfd.lean#L56-L57

import Mathlib
import Definitions.hex_8c.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_XiMulNu
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_a1.hex_09.Def_ReciprocityTheory_DualLattices_AinfFacts
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal
open GlobalTheory GlobalTheory.Published
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
attribute [instance] CycPerfd.ring CycPerfd.nonunit CycPerfd.complete

theorem GlobalTheory.Published.CycPerfd.over_refl {p : ℕ} [Fact p.Prime] (S : CycPerfd p) : S.Over S (RingHom.id _) := by sorry
