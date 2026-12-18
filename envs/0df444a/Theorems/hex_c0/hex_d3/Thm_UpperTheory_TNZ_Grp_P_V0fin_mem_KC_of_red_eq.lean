-- Prove2me | Theorems.hex_c0.hex_d3.Thm_UpperTheory_TNZ_Grp_P_V0fin_mem_KC_of_red_eq
-- name    : UpperTheory.TNZ.Grp.P_V0fin.mem_KC_of_red_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:24:47.505258+00:00
-- url     : https://prove2.me/theorems/c0d38040-f89b-5154-90be-d8460f386ada
-- title:
--   P V0fin: mem KC of red eq
-- statement:
--   The P V0fin construction uses the mem KC of red eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/MemKCOfRedEq.lean#L30-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/MemKCOfRedEq.lean#L30-L53

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_11.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_MemKCOfRedEq
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_TopStep_CongQ_red

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.P_V0fin
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.TNZ.Grp.P_V0fin.mem_KC_of_red_eq {n : ℕ} (r : ℕ) (g g' : ↥(KO k (Fin n))) (h : red r g = red r g') :
    ((g⁻¹ * g' : ↥(KO k (Fin n))) : GL (Fin n) k) ∈ KC k n r := by sorry
