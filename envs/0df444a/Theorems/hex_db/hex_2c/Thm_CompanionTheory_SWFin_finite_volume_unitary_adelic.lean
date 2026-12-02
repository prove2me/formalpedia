-- Prove2me | Theorems.hex_db.hex_2c.Thm_CompanionTheory_SWFin_finite_volume_unitary_adelic
-- name    : CompanionTheory.SWFin.finite_volume_unitary_adelic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T13:12:13.978198+00:00
-- url     : https://prove2.me/theorems/db2ce069-daa2-5dba-ad31-fd2d11d3ad6d
-- title:
--   SWFin: finite volume unitary adelic
-- statement:
--   The SWFin construction uses the finite volume unitary adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SiegelWeilFiniteness/Bridge.lean#L62-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SiegelWeilFiniteness/Bridge.lean#L62-L79

import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_a1.hex_a6.Def_GroundTheory_AutomorphicForms_HermitianExistenceLocal
import Definitions.hex_1b.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Statements
import Definitions.hex_0e.hex_70.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.SWFin
open NumberField GroundTheory.Automorphic Module MeasureTheory HeckeCharacterZeroLocus.SiegelWeilU GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped TensorProduct NumberField.AdeleRing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

theorem CompanionTheory.SWFin.finite_volume_unitary_adelic {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (hJ : IsUnit J.det)
    (h : ∀ (μ : Measure (unitaryPoints F E J 𝔸[F])) [μ.IsHaarMeasure],
      ∃ D : Set (unitaryPoints F E J 𝔸[F]), IsFundamentalDomain (unitaryDiagonal F J).range D μ ∧ μ D < ⊤)
    (S : Subgroup (GL (Fin M) (𝔸[F] ⊗[F] E))) (hS : S = unitaryPoints F E J 𝔸[F]) :
    letI : MeasurableSpace S := borel S
    AllSome (fun μ : Measure S => μ.IsHaarMeasure) fun μ =>
      AllSome (fun D : Set S => IsFundamentalDomain ((HFin 𝔸[F] (conj F E).toAlgHom J).subgroupOf S) D μ)
        fun D => μ D < ⊤ := by sorry
