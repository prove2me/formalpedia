-- Prove2me | Theorems.hex_af.hex_1b.Thm_PI_LocMassTypW_prim_smul
-- name    : PI.LocMassTypW.prim_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:45:16.384581+00:00
-- url     : https://prove2.me/theorems/af1bcadb-5575-583a-adac-05f7ca4dcbf5
-- title:
--   Loc Mass Typ W: prim smul
-- statement:
--   The Loc Mass Typ W construction uses the prim smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/ColumnAdditionFixesTranspose.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/ColumnAdditionFixesTranspose.lean#L59-L67

import Definitions.hex_a6.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_StepW
import Definitions.hex_fa.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_ColumnAdditionFixesTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))
variable {σ J v Λ}

theorem PI.LocMassTypW.prim_smul {k : HA (Fv F v) σ J} (hk : k ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v) {a : ℕ}
    {Y : TupV (E := E) v n a} (hY : IsPrim v Λ Y) : IsPrim v Λ (k • Y) := by sorry
