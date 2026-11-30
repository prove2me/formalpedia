-- Prove2me | Theorems.hex_6f.hex_a2.Thm_P2M_PI_LocMassTypW_SD_sat__ba17da1f202c
-- name    : P2M_PI_LocMassTypW_SD_sat__ba17da1f202c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:22:43.070098+00:00
-- url     : https://prove2.me/theorems/6fa225fb-aae5-5af9-b5ff-005e57880a8f
-- title:
--   P2 M PI Loc Mass Typ W SD sat  ba17da1f202c: P2 M PI Loc Mass Typ W SD sat  ba17da1f202c
-- statement:
--   The P2 M PI Loc Mass Typ W SD sat  ba17da1f202c construction uses the P2 M PI Loc Mass Typ W SD sat  ba17da1f202c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WProof.lean#L170-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WProof.lean#L170-L186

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

theorem P2M_PI_LocMassTypW_SD_sat__ba17da1f202c {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v) {n m : ℕ}
    (Zc : Fin m → Fin n → Fv F v ⊗[F] E) (hprim : ∀ c : Fin m → Fv F v ⊗[F] E,
      IntV v (∑ a, c a • Zc a) → ∀ a, c a ∈ OEv (E := E) v) (t : Fin m → Fv F v)
    (ht : ∀ i, ((Matrix.of fun i a => D.π₁ (Zc a i)) *ᵥ t) i ∈ v.adicCompletionIntegers F) :
    ∀ j, t j ∈ v.adicCompletionIntegers F := by sorry

alias «PI».«LocMassTypW».«SD».«sat₁» := P2M_PI_LocMassTypW_SD_sat__ba17da1f202c
