-- Prove2me | Theorems.hex_55.hex_84.Thm_GlobalTheory_MirrorToda_radial_chain
-- name    : GlobalTheory.MirrorToda.radial_chain
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:52:06.384384+00:00
-- url     : https://prove2.me/theorems/55848827-49de-5bd5-810d-6957276684e5
-- title:
--   Mirror Toda: radial chain
-- statement:
--   The Mirror Toda construction uses the radial chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MirrorTodaRadialOperatorPolynomialCoefficientLif.lean#L247-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MirrorTodaRadialOperatorPolynomialCoefficientLif.lean#L247-L303

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_03.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorSumPolynomialOperator
import Definitions.hex_62.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RootVectorActionCutoff
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
import Definitions.hex_67.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHeadV
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseIndexConstantInjective
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_68.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVOfEq
import Definitions.hex_db.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLFrozen
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_05.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MirrorTodaRadialOperatorPolynomialCoefficientLif
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MirrorToda
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem GlobalTheory.MirrorToda.radial_chain (X : ActualOps k r z z' π π') (L : R.LevelData (Pr (RadSp k r z z' π π')) r)
    (hX : IsActualLevel X L) (Y : ℂ) (Φ : RadSp k r z z' π π') (g : Mx k r)
    (G : ℕ → (Fin r → ℂ) → (Wq →L[ℂ] Wp))
    (h0 : ∀ c ∈ OmX r, (Φ : Fn k r (Wq →L[ℂ] Wp)) c g = G 0 c)
    (h1 : ∀ h : 0 < r, ∀ c ∈ OmX r, G 1 c = Y • G 0 c - pbOp ⟨0, h⟩ (G 0) c)
    (h2 : ∀ (m : ℕ) (h : m + 1 < r), ∀ c ∈ OmX r, G (m + 2) c = Y • G (m + 1) c - pbOp ⟨m + 1, h⟩ (G (m + 1)) c -
      (star (c ⟨m + 1, h⟩) / star (c ⟨m, by omega⟩)) • G m c) :
    ∀ c ∈ OmX r, (((L.Avr Y).1 Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g = G r c := by sorry
