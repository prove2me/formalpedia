-- Prove2me | Theorems.hex_a2.hex_43.Thm_UpperTheory_V_Th_Nm_cj_apply
-- name    : UpperTheory.V.Th.Nm.cj_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T11:04:50.128633+00:00
-- url     : https://prove2.me/theorems/a2430a39-e05d-5248-a340-6367238c416b
-- title:
--   Nm: cj apply
-- statement:
--   The Nm construction uses the cj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/NormsAndPolarizations/CjApply.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/NormsAndPolarizations/CjApply.lean#L18-L21

import Definitions.hex_41.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_OrdinaryHeckeAlgebraIntegral
import Definitions.hex_28.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_NormsAndPolarizations_CjApply
import Theorems.hex_dd.hex_20.Thm_Formalism_FourierDecayAlt_P_Cx2_cj_apply
import Theorems.hex_a0.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_cj_apply
import Theorems.hex_7b.hex_a8.Thm_Formalism_FourierDecayAlt_P_RuleGD_cj_apply
import Theorems.hex_1b.hex_a3.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_cj_apply
import Theorems.hex_69.hex_ac.Thm_Formalism_LFunctionChainParameters_LSmall_cj_apply
import Theorems.hex_ad.hex_55.Thm_Formalism_MainNotions_J_cj_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.HV Formalism.ConjugateSelfDual
open UpperTheory UpperTheory.V UpperTheory.V.Th UpperTheory.V.Th.Nm
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem UpperTheory.V.Th.Nm.cj_apply {G K : Type} [Group G] [CommRing K] (Q : GL (Fin n) K) (ρ : G →* GL (Fin n) K) (g : G) :
    cj Q ρ g = Q⁻¹ * ρ g * Q := by sorry
