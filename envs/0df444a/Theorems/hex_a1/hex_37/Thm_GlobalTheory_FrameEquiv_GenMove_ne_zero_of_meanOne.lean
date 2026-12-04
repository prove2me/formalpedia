-- Prove2me | Theorems.hex_a1.hex_37.Thm_GlobalTheory_FrameEquiv_GenMove_ne_zero_of_meanOne
-- name    : GlobalTheory.FrameEquiv.GenMove.ne_zero_of_meanOne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:54:44.103886+00:00
-- url     : https://prove2.me/theorems/a137adb5-795f-5152-aa66-348a66f90e27
-- title:
--   Gen Move: ne zero of mean One
-- statement:
--   The Gen Move construction uses the ne zero of mean One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HostHalfRootAddConjEqOne.lean#L70-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HostHalfRootAddConjEqOne.lean#L70-L74

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_59.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushFrame
import Definitions.hex_53.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanThetaAnFib
import Definitions.hex_c5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApplyPvNeZero
import Definitions.hex_50.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsObjMapPhi
import Definitions.hex_84.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnFibFrEqOfExLeftEq
import Definitions.hex_ca.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatrixIsRatOf
import Definitions.hex_eb.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvREqOfReadsSmul
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFormReindex
import Definitions.hex_6e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLetterRowWeightDictionary
import Definitions.hex_ef.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FramedPointGeneratorIsThetaLevelOne
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_35.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CastFrMemDom
import Definitions.hex_b0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelOneThetaEqSmulOfSelfDualLattice
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkings
import Definitions.hex_0b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameEqOrthonormalMulTriangular
import Definitions.hex_5e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaMultiplierUnitary
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NegBaseElementImNegBaseEmbedding
import Definitions.hex_95.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostHalfRootAddConjEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.FrameEquiv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.FrameEquiv GlobalTheory.FrameEquiv.GenMove
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Geo.Tor.Host E} {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} [Algebra c.F ℂ]
  {r g : ℕ}

theorem GlobalTheory.FrameEquiv.GenMove.ne_zero_of_meanOne {X : Data E r} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r}
    {x : Frame X.Ψ r} {L : Lt E r} {θ : (Fin g → ℂ) → ℂ} (h : MeanOne X bas idx x L θ) : θ ≠ 0 := by sorry
