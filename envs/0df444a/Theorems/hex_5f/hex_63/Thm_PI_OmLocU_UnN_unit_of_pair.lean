-- Prove2me | Theorems.hex_5f.hex_63.Thm_PI_OmLocU_UnN_unit_of_pair
-- name    : PI.OmLocU.UnN.unit_of_pair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:46:09.698125+00:00
-- url     : https://prove2.me/theorems/5f63d401-864e-5bb7-874f-964d53112a28
-- title:
--   Un N: unit of pair
-- statement:
--   The Un N construction uses the unit of pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/UnitOfPair.lean#L38-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/UnitOfPair.lean#L38-L83

import Mathlib
import Definitions.hex_7b.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SigRAlgebraMap
import Definitions.hex_5c.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_UnitOfPair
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix Formalism.UG PI.OmLocU.Orb PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem PI.OmLocU.UnN.unit_of_pair (hF : FixLoc σ v) (hstd : StdHyp σ J ψ)
    (hL : ∃ L : Submodule (𝓞 E) (Fin n → E), Submodule.IsLattice E L ∧ (L : Set (Fin n → E)) = Λ)
    (hsd : IsSDLoc σ J v Λ) {ι : Type} (X : ι → Fin n → Fv F v ⊗[F] E)
    (p q : Fin n → Fv F v ⊗[F] E) (hp : p ∈ PerpG σ J v Λ X) (hq : q ∈ PerpG σ J v Λ X)
    (t : Fv F v ⊗[F] E) (ht : t ∈ OEv (E := E) v)
    (hu : IsU v (t * hR (Fv F v) σ J q p + sigR (Fv F v) σ (t * hR (Fv F v) σ J q p))) :
    ∃ r ∈ PerpG σ J v Λ X, IsU v (hR (Fv F v) σ J r r) := by sorry
