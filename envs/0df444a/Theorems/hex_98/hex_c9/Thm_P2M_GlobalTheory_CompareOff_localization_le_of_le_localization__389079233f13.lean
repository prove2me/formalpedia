-- Prove2me | Theorems.hex_98.hex_c9.Thm_P2M_GlobalTheory_CompareOff_localization_le_of_le_localization__389079233f13
-- name    : P2M_GlobalTheory_CompareOff_localization_le_of_le_localization__389079233f13
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:21:34.37161+00:00
-- url     : https://prove2.me/theorems/98c9ee29-b2d1-5f8a-830d-ae00b84eba4f
-- title:
--   P2 M Global Theory Compare Off localization le of le localization  389079233f13: P2 M Global Theory Compare Off localization le of le localization  389079233f13
-- statement:
--   The P2 M Global Theory Compare Off localization le of le localization  389079233f13 construction uses the P2 M Global Theory Compare Off localization le of le localization  389079233f13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceLatticeLeSpanThetaSeriesAwayFromOwnPrime.lean#L37-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceLatticeLeSpanThetaSeriesAwayFromOwnPrime.lean#L37-L45

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_76.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrbitFamilyAdaptedLatticeSplitSupportStatement
import Definitions.hex_93.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceShortSeriesEqMulAdelicSeriesStatement
import Definitions.hex_fb.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulCoeffIntegral
import Definitions.hex_6f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseTupleThetaKernelTameCharacter
import Definitions.hex_ad.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseKernel
import Definitions.hex_64.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeLowerBlockVectorEqTranslateKernelDatumStatement
import Definitions.hex_8d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsThetaFunOOfThetaAt
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_9c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignAtBasePlaceEqEmbedding
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_3c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRangeSrcForm
import Definitions.hex_c0.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceLatticeLeSpanThetaSeriesAwayFromOwnPrime
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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
open GlobalTheory GlobalTheory.CompareOff
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open Formalism.HermitianLatticesTheory (localization₂)

theorem P2M_GlobalTheory_CompareOff_localization_le_of_le_localization__389079233f13 {Rr W : Type} [CommRing Rr] [AddCommGroup W] [Module Rr W] (p : Ideal Rr) [p.IsPrime]
    (L M : Submodule Rr W) (h : L ≤ localization₂ p M) : localization₂ p L ≤ localization₂ p M := by sorry

alias «GlobalTheory».«CompareOff».«localization_le_of_le_localization'» := P2M_GlobalTheory_CompareOff_localization_le_of_le_localization__389079233f13
