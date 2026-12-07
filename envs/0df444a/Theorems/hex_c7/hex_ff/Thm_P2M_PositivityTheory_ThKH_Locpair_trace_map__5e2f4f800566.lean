-- Prove2me | Theorems.hex_c7.hex_ff.Thm_P2M_PositivityTheory_ThKH_Locpair_trace_map__5e2f4f800566
-- name    : P2M_PositivityTheory_ThKH_Locpair_trace_map__5e2f4f800566
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:29:31.43948+00:00
-- url     : https://prove2.me/theorems/c7ff99d1-2844-56d8-8da3-c80e15773b9c
-- title:
--   P2 M Positivity Theory Th KH Locpair trace map  5e2f4f800566: P2 M Positivity Theory Th KH Locpair trace map  5e2f4f800566
-- statement:
--   The P2 M Positivity Theory Th KH Locpair trace map  5e2f4f800566 construction uses the P2 M Positivity Theory Th KH Locpair trace map  5e2f4f800566 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/LocpairAlg.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/LocpairAlg.lean#L40-L44

import Definitions.hex_52.hex_52.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LocalDef
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_5b.hex_79.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairAlg
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_EmbChart_compFin_tensAt
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_ed.hex_2d.Thm_GlobalTheory_EmbChart_tensAt_mul_right
import Theorems.hex_fe.hex_ce.Thm_GlobalTheory_EmbChart_tensAt_tmul
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locpair
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK PositivityTheory.ThKH.Locrep
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right tensAt tensAt_tmul compFin_tensAt tensAt_mul_right)
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']

theorem P2M_PositivityTheory_ThKH_Locpair_trace_map__5e2f4f800566 (f : R →ₐ[F] R') (y : R ⊗[F] E) :
    Algebra.trace R' _ (Algebra.TensorProduct.map f (AlgHom.id F E) y) = f (Algebra.trace R _ y) := by sorry

alias «PositivityTheory».«ThKH».«Locpair».«trace_map'» := P2M_PositivityTheory_ThKH_Locpair_trace_map__5e2f4f800566
