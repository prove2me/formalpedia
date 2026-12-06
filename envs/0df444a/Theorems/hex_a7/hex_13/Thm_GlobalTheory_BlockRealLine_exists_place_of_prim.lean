-- Prove2me | Theorems.hex_a7.hex_13.Thm_GlobalTheory_BlockRealLine_exists_place_of_prim
-- name    : GlobalTheory.BlockRealLine.exists_place_of_prim
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:50:17.698421+00:00
-- url     : https://prove2.me/theorems/a7132228-7d32-5597-80c9-1eaad4d03604
-- title:
--   Block Real Line: exists place of prim
-- statement:
--   The Block Real Line construction uses the exists place of prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRealLineBlockEmbeddingExpInfinitePlace.lean#L39-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRealLineBlockEmbeddingExpInfinitePlace.lean#L39-L75

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_80.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpGLiAddSmul
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_12.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfIsBlockEmb
import Definitions.hex_6c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineToGAdDerivative
import Definitions.hex_2d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplMapSplitProj
import Definitions.hex_e1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspBlockConstantTermVanishing
import Definitions.hex_03.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealLineBlockEmbeddingExpInfinitePlace
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.CuspBlock GlobalTheory.LFun.SplitTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.BlockRealLine
open Matrix
open scoped TensorProduct
open Formalism.UG (cT bc)
open GlobalTheory.CuspRep (Cinf infEq sInf infGL expGLi)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]

theorem GlobalTheory.BlockRealLine.exists_place_of_prim {R : Type} [CommRing R] (j : Ainf F ⊗[F] E ≃+* R) (e : R) (he : e * e = e)
    (hp : ∀ f : R, f * f = f → f * e = f → f = 0 ∨ f = e) (y : Ainf F ⊗[F] E) (hy : j y = e) :
    ∃ w : InfinitePlace F, ∀ w', w' ≠ w → infComp w' y = 0 := by sorry
