-- Prove2me | Theorems.hex_8d.hex_dd.Thm_P2M_GlobalTheory_SphEis_LeviLast_adMat_one__833b8f3d9132
-- name    : P2M_GlobalTheory_SphEis_LeviLast_adMat_one__833b8f3d9132
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T06:11:04.76649+00:00
-- url     : https://prove2.me/theorems/8ddd48ad-3e60-522f-8183-6f9d844b9278
-- title:
--   P2 M Global Theory Sph Eis Levi Last ad Mat one  833b8f3d9132: P2 M Global Theory Sph Eis Levi Last ad Mat one  833b8f3d9132
-- statement:
--   The P2 M Global Theory Sph Eis Levi Last ad Mat one  833b8f3d9132 construction uses the P2 M Global Theory Sph Eis Levi Last ad Mat one  833b8f3d9132 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardParabolicLeviNormOneLastColumnProdEquiv.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardParabolicLeviNormOneLastColumnProdEquiv.lean#L40-L40

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_d4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeCommonAdelicFixatorOfColumnsStatement
import Definitions.hex_3b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeNeTopOfContinuousMulEquivSubgroup
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsLv
import Definitions.hex_af.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSectionCommuteOfFixesIsotropicColumns
import Definitions.hex_41.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfFrameCols
import Definitions.hex_d4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneModularCharacter
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicLeviNormOneLastColumnProdEquiv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a7.hex_30.Thm_P2M_GlobalTheory_SphEis_ColImg_adMat_one__ce6fdfe99c15

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT bc)
noncomputable section
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.LeviLast
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}

theorem P2M_GlobalTheory_SphEis_LeviLast_adMat_one__833b8f3d9132 {a : ℕ} : adMat F (1 : Matrix (Fin a) (Fin a) E) = 1 := by sorry

alias «GlobalTheory».«SphEis».«LeviLast».«adMat_one'» := P2M_GlobalTheory_SphEis_LeviLast_adMat_one__833b8f3d9132
