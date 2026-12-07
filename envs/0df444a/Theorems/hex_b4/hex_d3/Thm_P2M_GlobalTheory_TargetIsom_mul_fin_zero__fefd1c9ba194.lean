-- Prove2me | Theorems.hex_b4.hex_d3.Thm_P2M_GlobalTheory_TargetIsom_mul_fin_zero__fefd1c9ba194
-- name    : P2M_GlobalTheory_TargetIsom_mul_fin_zero__fefd1c9ba194
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:00:33.009221+00:00
-- url     : https://prove2.me/theorems/b4d3f30a-bb6c-5eef-9b74-7a197394c61a
-- title:
--   P2 M Global Theory Target Isom mul fin zero  fefd1c9ba194: P2 M Global Theory Target Isom mul fin zero  fefd1c9ba194
-- statement:
--   The P2 M Global Theory Target Isom mul fin zero  fefd1c9ba194 construction uses the P2 M Global Theory Target Isom mul fin zero  fefd1c9ba194 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WittHyperbolicRankZeroProjMulEmb.lean#L139-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WittHyperbolicRankZeroProjMulEmb.lean#L139-L140

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_72.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctions
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_39.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHaarFundamentalDomainIsometryTransport
import Definitions.hex_be.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittHyperbolicRankZeroProjMulEmb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.TargetIsom
open GlobalTheory.Mem.Isom
variable {D : D7}
variable {T T₀ : HSp D} (d : HypDec T T₀ 0)

theorem P2M_GlobalTheory_TargetIsom_mul_fin_zero__fefd1c9ba194 {m n : ℕ} (A : Mx D m 0) (B : Mx D 0 n) : A ⬝ B = 0 := by sorry

alias «GlobalTheory».«TargetIsom».«mul_fin_zero'» := P2M_GlobalTheory_TargetIsom_mul_fin_zero__fefd1c9ba194
