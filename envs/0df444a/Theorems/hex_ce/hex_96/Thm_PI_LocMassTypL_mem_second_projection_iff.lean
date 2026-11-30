-- Prove2me | Theorems.hex_ce.hex_96.Thm_PI_LocMassTypL_mem_second_projection_iff
-- name    : PI.LocMassTypL.mem_second_projection_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:44:56.919381+00:00
-- url     : https://prove2.me/theorems/ce965e5a-c514-54c9-bffc-76907556dcfd
-- title:
--   Loc Mass Typ L: mem second projection iff
-- statement:
--   The Loc Mass Typ L construction uses the mem second projection iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/MemSecondProjectionIff.lean#L146-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/MemSecondProjectionIff.lean#L146-L162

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

theorem PI.LocMassTypL.mem_second_projection_iff {J : Matrix (Fin n) (Fin n) E} {Λ : Set (Fin n → E)} (hSD : IsSDLoc σ J v Λ)
    (hJ : ∀ i j, σ (J j i) = J i j) (b : Fin n → Fv F v) :
    b ∈ (latLoc (E := E) v Λ).map (pr2 D) ↔
      ∀ a ∈ (latLoc (E := E) v Λ).map (pr1 D), a ⬝ᵥ (Mj D J *ᵥ b) ∈ v.adicCompletionIntegers F := by sorry
