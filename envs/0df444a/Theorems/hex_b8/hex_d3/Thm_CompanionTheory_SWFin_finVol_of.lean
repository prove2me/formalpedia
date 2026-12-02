-- Prove2me | Theorems.hex_b8.hex_d3.Thm_CompanionTheory_SWFin_finVol_of
-- name    : CompanionTheory.SWFin.finVol_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T13:12:13.018178+00:00
-- url     : https://prove2.me/theorems/b8d3b01c-b4e1-5fd8-b094-79bcca76d67e
-- title:
--   SWFin: fin Vol of
-- statement:
--   The SWFin construction uses the fin Vol of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SiegelWeilFiniteness/Bridge.lean#L81-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SiegelWeilFiniteness/Bridge.lean#L81-L104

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

theorem CompanionTheory.SWFin.finVol_of (hC : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E] (M : ℕ)
      (h : HermitianForm F E (Fin M → E)), AdelicCovolumeFinite.Statement h (Pi.basisFun E (Fin M)))
    (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : IsCMExt F E σ) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J) : FinVol F E σ M J := by sorry
