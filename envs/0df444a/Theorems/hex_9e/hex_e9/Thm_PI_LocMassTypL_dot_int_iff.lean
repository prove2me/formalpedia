-- Prove2me | Theorems.hex_9e.hex_e9.Thm_PI_LocMassTypL_dot_int_iff
-- name    : PI.LocMassTypL.dot_int_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:43:19.429135+00:00
-- url     : https://prove2.me/theorems/9ee9e6c9-fbbe-50cc-90ef-2b68566a7589
-- title:
--   Loc Mass Typ L: dot int iff
-- statement:
--   The Loc Mass Typ L construction uses the dot int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/MemSecondProjectionIff.lean#L212-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/MemSecondProjectionIff.lean#L212-L227

import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
import Definitions.hex_36.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_LatBasis
import Definitions.hex_e9.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_MemSecondProjectionIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypL
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
  PI.LocMassTypW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v) {n : ℕ}

theorem PI.LocMassTypL.dot_int_iff (w : Fin n → Fv F v) :
    (∀ c : Fin n → Fv F v, (∀ i, c i ∈ v.adicCompletionIntegers F) → c ⬝ᵥ w ∈ v.adicCompletionIntegers F) ↔
      ∀ j, w j ∈ v.adicCompletionIntegers F := by sorry
