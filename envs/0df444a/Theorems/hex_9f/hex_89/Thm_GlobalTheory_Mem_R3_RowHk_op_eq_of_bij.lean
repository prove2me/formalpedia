-- Prove2me | Theorems.hex_9f.hex_89.Thm_GlobalTheory_Mem_R3_RowHk_op_eq_of_bij
-- name    : GlobalTheory.Mem.R3.RowHk.op_eq_of_bij
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:07:53.22192+00:00
-- url     : https://prove2.me/theorems/9f8955a8-5d65-570c-a00f-ac30a83bb83b
-- title:
--   Row Hk: op eq of bij
-- statement:
--   The Row Hk construction uses the op eq of bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitHeckeRowsEqDoubleCosetOperators.lean#L411-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitHeckeRowsEqDoubleCosetOperators.lean#L411-L447

import Mathlib
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_9a.hex_6f.Def_Formalism_LocalToGlobal_Columns_MtHeckeSum
import Definitions.hex_cd.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqZero
import Definitions.hex_05.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteAdelicUnitaryConjIntegralFrame
import Definitions.hex_f1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceSupportLevelStandardCoordinates
import Definitions.hex_5a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftFormLevelSplitsAtOffLevelSplitPlace
import Definitions.hex_a2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftLevelTypeTrivialSplitPlaceSupport
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdentityIntegralUnitaryFrameCoordinatesOfUnitGra
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_40.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicPointFinitePartEqRealOneStatement
import Definitions.hex_92.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjUniformizerIsUniformizerConjPrimeStatement
import Definitions.hex_e2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitIdempotentAtConjugatePrimeStatement
import Definitions.hex_b0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjPrimeIdempotentMulEqZeroOfVanishingAtPlaceStatement
import Definitions.hex_f5.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCompletedSelfDualLatticeIffIntegralStdFrameStatement
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameTransportEtaSupportedAtPlaceIdempotentStatement
import Definitions.hex_8e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeElementInvLatticeClausesOfFrameConjStatement
import Definitions.hex_e1.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeElementUniformizerRatioDeterminantStatement
import Definitions.hex_00.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitHeckeRowsEqDoubleCosetOperators
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
open GlobalTheory.Mem.R3.LiftBrg GlobalTheory.Mem.R3.LiftBrg.SplitLoc
set_option maxHeartbeats 2000000
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowHk

theorem GlobalTheory.Mem.R3.RowHk.op_eq_of_bij (X : Stages) {px : PreX X.B.toPre} (I : Col2.ColIn X.B px) (hX : X.B.fields.Ok) (U : Set I.ι)
    (Xg : Finset (Gc X.B px → X.B.LL)) (tr : TrI X.B px) (cX : CoefA X.toD7.sp.X') (t : TupU I U)
    {J : Subgroup (Bridge.Gf X.toD7.sp.X')} {χ : J →* ℂˣ}
    (x : (famR X I hX U Xg tr).A.ok t × ℕ) (hA : Finset (Bridge.Gf X.toD7.sp.X'))
    (hB : ∀ g, Set.BijOn (fun a => RowAd.decoAd X I t (g * a)) (hA : Set (Bridge.Gf X.toD7.sp.X'))
      (Formalism.L2.Col.DecoSet.heckeSet x.1.1.1.asIdeal x.2 (RowAd.decoAd X I t g)))
    (P : Bridge.ClassPres (Bridge.ratF X.toD7.sp.X') ((famR X I hX U Xg tr).A.MtildeCSD t) X.toD7.what₂.embLL cX.coef.ρ J χ)
    (hR : RowAd.ReadsDeco X I hX Xg tr cX t P)
    (f : ((famR X I hX U Xg tr).A.MtildeCSD t).Forms) :
    P.ext (((famR X I hX U Xg tr).A.heckeR t x f : ((famR X I hX U Xg tr).A.MtildeCSD t).Forms) :
      ((famR X I hX U Xg tr).A.MtildeCSD t).Cl → ((famR X I hX U Xg tr).A.MtildeCSD t).V) =
      Bridge.dcOp hA (P.ext (f : ((famR X I hX U Xg tr).A.MtildeCSD t).Cl → ((famR X I hX U Xg tr).A.MtildeCSD t).V)) := by sorry
