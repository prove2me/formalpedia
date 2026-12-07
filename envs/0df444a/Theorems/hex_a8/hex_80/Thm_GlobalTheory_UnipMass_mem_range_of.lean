-- Prove2me | Theorems.hex_a8.hex_80.Thm_GlobalTheory_UnipMass_mem_range_of
-- name    : GlobalTheory.UnipMass.mem_range_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:00:35.81137+00:00
-- url     : https://prove2.me/theorems/a8804f9e-a612-5cc4-a7bf-e540d1137c17
-- title:
--   Unip Mass: mem range of
-- statement:
--   The Unip Mass construction uses the mem range of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnipotentFundamentalDomain.lean#L145-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnipotentFundamentalDomain.lean#L145-L157

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
import Definitions.hex_ab.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactLatticeUnitCovolumeStatement
import Definitions.hex_ec.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteRationalPointsSubgroupStatement
import Definitions.hex_c7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedNonzeroStatement
import Definitions.hex_ff.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactFundamentalSetStatement
import Definitions.hex_bb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergMatrixPreservesFormStatement
import Definitions.hex_ef.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergMatrixMulStatement
import Definitions.hex_e4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairDecompositionStatement
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipMass
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipMass
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnipMass.mem_range_of {n : ℕ} (g : GL (Fin n) (AE F E)) (M M' : Matrix (Fin n) (Fin n) E)
    (h1 : (g : Matrix (Fin n) (Fin n) (AE F E)) = M.map (inclR (F := F) (AF F)))
    (h2 : ((g⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) = M'.map (inclR (F := F) (AF F))) :
    g ∈ (Matrix.GeneralLinearGroup.map (n := Fin n) (inclR (F := F) (E := E) (AF F))).range := by sorry
