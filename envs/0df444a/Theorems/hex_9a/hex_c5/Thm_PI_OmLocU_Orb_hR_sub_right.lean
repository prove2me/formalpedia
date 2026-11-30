-- Prove2me | Theorems.hex_9a.hex_c5.Thm_PI_OmLocU_Orb_hR_sub_right
-- name    : PI.OmLocU.Orb.hR_sub_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:32:20.478229+00:00
-- url     : https://prove2.me/theorems/9ac5b6e4-5e03-5036-8398-e1ff47a797c9
-- title:
--   Orb: h R sub right
-- statement:
--   The Orb construction uses the h R sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/OrbAllOfOrthoB.lean#L179-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/OrbAllOfOrthoB.lean#L179-L181

import Mathlib
import Definitions.hex_8a.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ProdEta
import Definitions.hex_16.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OrbAllOfOrthoB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.Orb
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem PI.OmLocU.Orb.hR_sub_right (x y z : Fin n → Fv F v ⊗[F] E) :
    hR (Fv F v) σ J x (y - z) = hR (Fv F v) σ J x y - hR (Fv F v) σ J x z := by sorry
