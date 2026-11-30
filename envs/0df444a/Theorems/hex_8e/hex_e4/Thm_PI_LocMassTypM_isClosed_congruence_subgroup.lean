-- Prove2me | Theorems.hex_8e.hex_e4.Thm_PI_LocMassTypM_isClosed_congruence_subgroup
-- name    : PI.LocMassTypM.isClosed_congruence_subgroup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:27:55.2104+00:00
-- url     : https://prove2.me/theorems/8ee4d3cd-844a-4674-9bbd-78d04725ae06
-- title:
--   Loc Mass Typ M: is Closed congruence subgroup
-- statement:
--   The Loc Mass Typ M construction uses the is Closed congruence subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IsClosedCongruenceSubgroup.lean#L294-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IsClosedCongruenceSubgroup.lean#L294-L298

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
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))

theorem PI.LocMassTypM.isClosed_congruence_subgroup (hSD : IsSDLoc σ J v Λ) {g : ℕ} (hg : g.Prime) {r : ℕ} (P : Frame E n r) :
    IsClosed (K1 σ J v Λ g P) := by sorry
