-- Prove2me | Theorems.hex_79.hex_f3.Thm_PI_OmLocU_Orb_isUnit_det_colM
-- name    : PI.OmLocU.Orb.isUnit_det_colM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:32:19.640371+00:00
-- url     : https://prove2.me/theorems/79f3e7b2-5866-51de-829e-54bda7000452
-- title:
--   Orb: is Unit det col M
-- statement:
--   The Orb construction uses the is Unit det col M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/OrbAllOfOrthoB.lean#L59-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/OrbAllOfOrthoB.lean#L59-L64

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

theorem PI.OmLocU.Orb.isUnit_det_colM {a : ℕ} (h : a ≤ n) (T : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) (hT : IsUnit T.det)
    (Z : Fin n → Fin n → Fv F v ⊗[F] E) (hZ : gramR (Fv F v) σ J Z = gT v h T) : IsUnit (colM v Z).det := by sorry
