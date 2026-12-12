-- Prove2me | Theorems.hex_84.hex_ef.Thm_GlobalTheory_FockBottom_low_weights
-- name    : GlobalTheory.FockBottom.low_weights
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:13:13.600648+00:00
-- url     : https://prove2.me/theorems/84ef7001-8daf-5568-b7d6-9af2c4d2c09d
-- title:
--   Fock Bottom: low weights
-- statement:
--   The Fock Bottom construction uses the low weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBMatchedThetaLocal.lean#L342-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBMatchedThetaLocal.lean#L342-L425

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_08.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JmConjTranspose
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixPartEqBotOfLt
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterComponentDegreeLowerBound
import Definitions.hex_ad.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealFrameExistsStatement
import Definitions.hex_97.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealLineFirstStatement
import Definitions.hex_f6.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealLineSecondStatement
import Definitions.hex_45.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealLineThirdStatement
import Definitions.hex_80.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleEigenspaceSupStatement
import Definitions.hex_52.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartCompactStableStatement
import Definitions.hex_68.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartInvariantSubmoduleDenseStatement
import Definitions.hex_5e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartLeFixedPartImageStatement
import Definitions.hex_66.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowDegreeLeFixedDegreeStatement
import Definitions.hex_ae.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanThetaPolynomialLiftExistsStatement
import Definitions.hex_0c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanPolynomialTensorCharacterStatement
import Definitions.hex_15.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzeroStatement
import Definitions.hex_3d.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpanStatement
import Definitions.hex_97.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBMatchedThetaLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.RealLift Formalism.BasicNotions.TH GlobalTheory.FockBridge
open GlobalTheory GlobalTheory.FockBottom
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
  {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} {Rm : RealMaps F a a'}
  {Rf : FinMaps F a a'} {A : InfinitePlace F → Matrix (Fin a) (Ix (a - G.p) G.p) ℂ}
  {C : InfinitePlace F → Matrix (Fin (a + a')) (Ix (a + a' - (G.p + G.q)) (G.p + G.q)) ℂ}
  {Φ : Tens F (a - G.p) G.p (a + a' - (G.p + G.q)) (G.p + G.q) →ₗ[ℂ] SInf F (Fin a × Fin (a + a'))}
open GlobalTheory.KFixIrr

theorem GlobalTheory.FockBottom.low_weights (hKP : KP) (hM : IsMatched B G X om om' Rm Rf) (hD : IsFockData B G.M A C Φ) (w : InfinitePlace F)
    (r : Fin (a + a' - (G.p + G.q))) (s : Fin (G.p + G.q)) :
    lowPartInf B G.M Rm.p ≤ ⨆ n : ℕ × ℕ,
      (fockOp (Rm.p ∘ₗ Φ) w (Eab (.inl r) (.inl r))).eigenspace ((((a - G.p : ℕ) : ℂ) - G.p) / 2 + n.1) ⊓
      (fockOp (Rm.p ∘ₗ Φ) w (Eab (.inr s) (.inr s))).eigenspace (-((((a - G.p : ℕ) : ℂ) - G.p) / 2) + n.2) := by sorry
