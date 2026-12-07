-- Prove2me | Theorems.hex_53.hex_65.Thm_GlobalTheory_T_kernelDatum_thetaSeries_shape_at_d_adaptedBases
-- name    : GlobalTheory.T.kernelDatum_thetaSeries_shape_at_d_adaptedBases
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:50:25.232334+00:00
-- url     : https://prove2.me/theorems/5365d1e9-20f1-5f5f-87ff-be681bdf632c
-- title:
--   T: kernel Datum theta Series shape at d adapted Bases
-- statement:
--   The T construction uses the kernel Datum theta Series shape at d adapted Bases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelDatumThetaSeriesShapeAtDAdaptedBasesStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelDatumThetaSeriesShapeAtDAdaptedBasesStatement.lean#L10-L11

import Mathlib
import Definitions.hex_da.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumThetaSeriesShapeAtDAdaptedBases
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumThetaSeriesShapeAtDAdaptedBasesStatement
import Theorems.hex_c7.hex_6c.Thm_Formalism_BasicNotions_nuRowOK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kernelDatum_thetaSeries_shape_at_d_adaptedBases : GlobalTheory.ThLoc.Inputs → ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), t.Hyp → t.Adapted → ∀ ep be sg, OrbitPlaces.ThetaKernelShapeAtD (OrbitPlaces.ofKer (nuRowOK D) t.ent ep be sg) Y := by sorry
