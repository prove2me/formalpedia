-- Prove2me | Theorems.hex_bf.hex_b0.Thm_GlobalTheory_HeckeSup_exists_transform
-- name    : GlobalTheory.HeckeSup.exists_transform
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T20:49:02.248478+00:00
-- url     : https://prove2.me/theorems/bfb08dc0-353f-583c-98e6-274118b6e311
-- title:
--   Hecke Sup: exists transform
-- statement:
--   The Hecke Sup construction uses the exists transform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BaseEmbeddingReadingEvalAdelicFunction.lean#L174-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BaseEmbeddingReadingEvalAdelicFunction.lean#L174-L195

import Mathlib
import Definitions.hex_90.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TransformIntegral
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShiftSubTranslate
import Definitions.hex_b7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGenReadsOfUnitAt
import Definitions.hex_c1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelExtensionThirdStatement
import Definitions.hex_3c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PureTensorOSmul
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_00.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseEmbeddingReadingEvalAdelicFunction
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeSup
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult
  Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Lev Formalism.L2.NTheta
open GlobalTheory.IndefiniteRowSideFullHecke.LatticesOverBalls
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
variable {T R κ v₀}
omit [Algebra T.Q.c.F D.what₂.LL]

theorem GlobalTheory.HeckeSup.exists_transform (hT : GlobalTheory.IndefiniteRowSideFullHecke.SplitOffDetection.HeckeTransform) (hP : GlobalTheory.IndefiniteRowSideFullHecke.HeckePrimeDetection.HeckePointLaws) (hL : LawsJ T)
    (i : Fin D.R.m) {P : Ideal (𝓞 D.host.E)} {p k : ℕ} (hSO : GlobalTheory.IndefiniteRowSideFullHecke.SplitOffDetection.IsSplitOff T.Q.l P p) (hk : k ≤ D.R.r)
    (cq : T.Q.c.F) {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ} (ha : Dom a n) :
    ∀ f ∈ T.cuspA ((i : ℕ) + 1) a n, ∃ g ∈ T.cuspA ((i : ℕ) + 1) a n,
      GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues.GeoHecke T ((i : ℕ) + 1) P p k (hkScal T.Q.c cq P k n) f g := by sorry
