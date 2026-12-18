-- Prove2me | Theorems.hex_4a.hex_4e.Thm_UpperTheory_TNZ_Grp_P_V0stable_alg_inj
-- name    : UpperTheory.TNZ.Grp.P_V0stable.alg_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:57:25.100386+00:00
-- url     : https://prove2.me/theorems/4a4e4a77-d0b9-5c35-a9a9-7edd1db116e2
-- title:
--   P V0stable: alg inj
-- statement:
--   The P V0stable construction uses the alg inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/StepV0Stable.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/StepV0Stable.lean#L18-L18

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_15.hex_95.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_StepV0Stable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4f.hex_6c.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_alg_inj
import Theorems.hex_ed.hex_ff.Thm_Formalism_L2_SG_Pf_LocUnramP_alg_inj
import Theorems.hex_62.hex_9f.Thm_GlobalTheory_SplitCoord_alg_inj
import Theorems.hex_ff.hex_b4.Thm_GlobalTheory_VacInert_alg_inj
import Theorems.hex_1f.hex_1e.Thm_PI_SRW_alg_inj
import Theorems.hex_9e.hex_01.Thm_PI_TermsAtPtFiniteW_CellW_alg_inj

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
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_V0stable
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.TNZ.Grp.P_V0stable.alg_inj : Function.Injective (algebraMap 𝒪[k] k) := by sorry
