-- Prove2me | Theorems.hex_53.hex_ca.Thm_P2M_PI_LocMassTypW_SD_sat__ae3df7863da9
-- name    : P2M_PI_LocMassTypW_SD_sat__ae3df7863da9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:22:43.034761+00:00
-- url     : https://prove2.me/theorems/53ca33de-d3a5-529c-b970-a942741698fc
-- title:
--   P2 M PI Loc Mass Typ W SD sat  ae3df7863da9: P2 M PI Loc Mass Typ W SD sat  ae3df7863da9
-- statement:
--   The P2 M PI Loc Mass Typ W SD sat  ae3df7863da9 construction uses the P2 M PI Loc Mass Typ W SD sat  ae3df7863da9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WProof.lean#L188-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WProof.lean#L188-L205

import Definitions.hex_51.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitDecomp
import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_PI_LocMassTypW_SD_sat__ae3df7863da9 {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v) {n m : ℕ}
    (Zc : Fin m → Fin n → Fv F v ⊗[F] E) (hprim : ∀ c : Fin m → Fv F v ⊗[F] E,
      IntV v (∑ a, c a • Zc a) → ∀ a, c a ∈ OEv (E := E) v) (t : Fin m → Fv F v)
    (ht : ∀ i, ((Matrix.of fun i a => D.π₂ (Zc a i)) *ᵥ t) i ∈ v.adicCompletionIntegers F) :
    ∀ j, t j ∈ v.adicCompletionIntegers F := by sorry

alias «PI».«LocMassTypW».«SD».«sat₂» := P2M_PI_LocMassTypW_SD_sat__ae3df7863da9
