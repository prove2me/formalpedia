-- Prove2me | Theorems.hex_a7.hex_aa.Thm_P2M_GlobalTheory_ArchSchB_Iso_gram_x__5a1fa3f81622
-- name    : P2M_GlobalTheory_ArchSchB_Iso_gram_x__5a1fa3f81622
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:48:01.206031+00:00
-- url     : https://prove2.me/theorems/a7aa3234-c055-549d-98ec-bb7c044a2d40
-- title:
--   P2 M Global Theory Arch Sch B Iso gram x  5a1fa3f81622: P2 M Global Theory Arch Sch B Iso gram x  5a1fa3f81622
-- statement:
--   The P2 M Global Theory Arch Sch B Iso gram x  5a1fa3f81622 construction uses the P2 M Global Theory Arch Sch B Iso gram x  5a1fa3f81622 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleAdaptedLagrangianEq.lean#L106-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleAdaptedLagrangianEq.lean#L106-L111

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtVecMulVecRight
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetAdditiveSubgroup
import Definitions.hex_f5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleAdaptedLagrangianEq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch GlobalTheory.ArchSchB
noncomputable section
open GlobalTheory GlobalTheory.ArchSchB GlobalTheory.ArchSchB.Iso
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_ArchSchB_Iso_gram_x__5a1fa3f81622 {B : Base F E} {n n₁ i₀ i₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁}
    (hH : H.IsAdapted σ B Y Y₁ i₀ i₁) (hflip : ∀ u v, form σ Y.J u v = 0 → form σ Y.J v u = 0) :
    (Matrix.replicateCol Unit H.x)ᵀ * Y.J * H.ι.map σ = 0 := by sorry

alias «GlobalTheory».«ArchSchB».«Iso».«gram_xι» := P2M_GlobalTheory_ArchSchB_Iso_gram_x__5a1fa3f81622
