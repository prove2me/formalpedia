-- Prove2me | Theorems.hex_59.hex_21.Thm_PI_LocMassTypM_eventually_pow_smul_mem
-- name    : PI.LocMassTypM.eventually_pow_smul_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:43:48.183137+00:00
-- url     : https://prove2.me/theorems/5921d865-666e-553f-8394-60458972909d
-- title:
--   Loc Mass Typ M: eventually pow smul mem
-- statement:
--   The Loc Mass Typ M construction uses the eventually pow smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IsClosedCongruenceSubgroup.lean#L139-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IsClosedCongruenceSubgroup.lean#L139-L149

import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Definitions.hex_2a.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IsClosedCongruenceSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypM
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol MeasureTheory NumberField IsDedekindDomain
  Topology Filter
open scoped TensorProduct
open PI.LocMassTypW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] t2Space_fv_tensorProduct sc_tensV lc_tensV borel_tensV
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem PI.LocMassTypM.eventually_pow_smul_mem {g : ℕ} (hgv : (g : 𝓞 F) ∈ v.asIdeal) {a : ℕ}
    (c : Fin a → Fv F v ⊗[F] E) : ∃ N : ℕ, ∀ i, (g : Fv F v) ^ N • c i ∈ OEv (E := E) v := by sorry
