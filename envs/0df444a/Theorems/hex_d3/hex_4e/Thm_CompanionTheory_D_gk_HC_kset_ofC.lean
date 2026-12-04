-- Prove2me | Theorems.hex_d3.hex_4e.Thm_CompanionTheory_D_gk_HC_kset_ofC
-- name    : CompanionTheory.D.gk.HC.kset_ofC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:32:19.342669+00:00
-- url     : https://prove2.me/theorems/d34e2c4e-c288-5f53-a4f7-ba7a5dd9781b
-- title:
--   HC: kset of C
-- statement:
--   The HC construction uses the kset of C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/BoundedOperators.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/BoundedOperators.lean#L32-L41

import Definitions.hex_d0.hex_c5.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_AdmissibleVectors
import Definitions.hex_24.hex_49.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_BoundedOperators
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH (GrpData URep GKMod Mat upq KFin)
variable {p q : ℕ} {T : GrpData p q}

theorem CompanionTheory.D.gk.HC.kset_ofC {k : T.G} (hk : k ∈ T.Kset) : rx (covC T k) ∈ Formalism.REAL.Kset (epq p q) := by sorry
