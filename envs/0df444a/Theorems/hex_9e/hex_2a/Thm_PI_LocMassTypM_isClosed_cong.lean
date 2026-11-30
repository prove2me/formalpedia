-- Prove2me | Theorems.hex_9e.hex_2a.Thm_PI_LocMassTypM_isClosed_cong
-- name    : PI.LocMassTypM.isClosed_cong
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:21:24.548474+00:00
-- url     : https://prove2.me/theorems/9e2ae268-ad27-5b94-ba4f-ca7a57b25ba8
-- title:
--   Loc Mass Typ M: is Closed cong
-- statement:
--   The Loc Mass Typ M construction uses the is Closed cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IsClosedCongruenceSubgroup.lean#L254-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IsClosedCongruenceSubgroup.lean#L254-L272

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

theorem PI.LocMassTypM.isClosed_cong (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (hSD : IsSDLoc σ J v Λ)
    {g : ℕ} (hg : g.Prime) {r : ℕ} {Z : Type} [TopologicalSpace Z]
    (f1 f2 : Z → TupV (E := E) v n (r + 1)) (h1 : Continuous f1) (h2 : Continuous f2) :
    IsClosed {z | ∀ a, ∃ y ∈ latLoc (E := E) v Λ,
      locF v (f2 z) a - locF v (f1 z) a = sc (E := E) v (g : Fv F v) • y} := by sorry
