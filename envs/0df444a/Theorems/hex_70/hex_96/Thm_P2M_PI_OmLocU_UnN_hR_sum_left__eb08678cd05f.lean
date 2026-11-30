-- Prove2me | Theorems.hex_70.hex_96.Thm_P2M_PI_OmLocU_UnN_hR_sum_left__eb08678cd05f
-- name    : P2M_PI_OmLocU_UnN_hR_sum_left__eb08678cd05f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:40:05.094381+00:00
-- url     : https://prove2.me/theorems/70968328-3352-587c-a2a9-39be689fcccf
-- title:
--   P2 M PI Om Loc U Un N h R sum left  eb08678cd05f: P2 M PI Om Loc U Un N h R sum left  eb08678cd05f
-- statement:
--   The P2 M PI Om Loc U Un N h R sum left  eb08678cd05f construction uses the P2 M PI Om Loc U Un N h R sum left  eb08678cd05f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/SigRAlgebraMap.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/SigRAlgebraMap.lean#L52-L57

import Mathlib
import Definitions.hex_2b.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OrbAllOfNorm
import Definitions.hex_7b.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SigRAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.UnN
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix Formalism.UG PI.OmLocU.Orb
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem P2M_PI_OmLocU_UnN_hR_sum_left__eb08678cd05f {ι : Type} (s : Finset ι) (f : ι → Fin n → Fv F v ⊗[F] E) (z : Fin n → Fv F v ⊗[F] E) :
    hR (Fv F v) σ J (∑ k ∈ s, f k) z = ∑ k ∈ s, hR (Fv F v) σ J (f k) z := by sorry

alias «PI».«OmLocU».«UnN».«hR_sum_left'» := P2M_PI_OmLocU_UnN_hR_sum_left__eb08678cd05f
