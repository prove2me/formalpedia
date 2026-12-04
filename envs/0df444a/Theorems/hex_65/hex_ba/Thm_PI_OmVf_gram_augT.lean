-- Prove2me | Theorems.hex_65.hex_ba.Thm_PI_OmVf_gram_augT
-- name    : PI.OmVf.gram_augT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:59:26.640637+00:00
-- url     : https://prove2.me/theorems/65ba28b9-8c22-540d-a93a-231ef92d5bd4
-- title:
--   Om Vf: gram aug T
-- statement:
--   The Om Vf construction uses the gram aug T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/GramAugT.lean#L41-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/GramAugT.lean#L41-L54

import Mathlib
import Definitions.hex_0c.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_QuadRoot
import Definitions.hex_21.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_IsoExtOf
import Definitions.hex_4b.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_NormOneUnitFixedPoints
import Definitions.hex_b6.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_TrOntoHolds
import Definitions.hex_86.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_GramAugT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmVf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.OmLocU PI.OmVd IsLocalRing
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem PI.OmVf.gram_augT {a : ℕ} (X : TupV (E := E) v n a) (w : Fin n → Fv F v ⊗[F] E) (z : Fin a)
    (h1 : ∀ i, hR (Fv F v) σ J (X i) w = if i = z then 1 else 0)
    (h2 : ∀ i, hR (Fv F v) σ J w (X i) = if i = z then 1 else 0) (h3 : hR (Fv F v) σ J w w = 0) :
    gramR (Fv F v) σ J (augT v X w) = bordM v (gramR (Fv F v) σ J X) z := by sorry
