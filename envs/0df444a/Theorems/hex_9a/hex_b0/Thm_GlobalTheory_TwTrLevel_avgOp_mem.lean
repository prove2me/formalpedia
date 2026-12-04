-- Prove2me | Theorems.hex_9a.hex_b0.Thm_GlobalTheory_TwTrLevel_avgOp_mem
-- name    : GlobalTheory.TwTrLevel.avgOp_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:04:52.080482+00:00
-- url     : https://prove2.me/theorems/9ab0ca42-9884-530f-8bf1-dcad14f8b680
-- title:
--   Tw Tr Level: avg Op mem
-- statement:
--   The Tw Tr Level construction uses the avg Op mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevOpMemFixed.lean#L156-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevOpMemFixed.lean#L156-L181

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_1f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpMemFixed
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwTrLevel
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.TwTrLevel.avgOp_mem (ρ : Representation ℂ G V) (K' K'' : Subgroup G) [Finite (K' ⧸ K''.subgroupOf K')] (u : V)
    (hu : u ∈ fixed ρ K'') : avgOp ρ K' K'' u ∈ fixed ρ K' := by sorry
