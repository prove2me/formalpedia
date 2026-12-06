-- Prove2me | Theorems.hex_5b.hex_91.Thm_GlobalTheory_BlockForms_LeviLoc_conj_leviEmb
-- name    : GlobalTheory.BlockForms.LeviLoc.conj_leviEmb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:39:36.829449+00:00
-- url     : https://prove2.me/theorems/5b919f0f-01b1-56c6-9c1d-39cd0b2e01dd
-- title:
--   Levi Loc: conj levi Emb
-- statement:
--   The Levi Loc construction uses the conj levi Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplMapSplitProj.lean#L104-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplMapSplitProj.lean#L104-L110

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
import Definitions.hex_2d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplMapSplitProj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.CuspBlock GlobalTheory.LFun.SplitTie
open Formalism.UG (cT)
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BlockForms GlobalTheory.BlockForms.LeviLoc
variable (R : Type) [CommRing R] {l d n : ℕ}
variable {R}

theorem GlobalTheory.BlockForms.LeviLoc.conj_leviEmb (hld : l + d ≤ n) (B : GL (Fin n) R) (g : GL (Fin d) R) {X : Matrix (Fin n) (Fin d) R}
    {Y' : Matrix (Fin d) (Fin n) R} (h1 : B.1 * blkId R hld = X) (h2 : Y' * B.1 = (blkId R hld)ᵀ) :
    1 + X * (g.1 - 1) * Y' = (B * GlobalTheory.SmGL.leviEmb R (tripPlace hld) (midHom R l d n g) * B⁻¹).1 := by sorry
