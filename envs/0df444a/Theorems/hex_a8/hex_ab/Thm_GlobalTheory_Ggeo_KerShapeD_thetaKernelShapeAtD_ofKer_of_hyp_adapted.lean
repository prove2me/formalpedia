-- Prove2me | Theorems.hex_a8.hex_ab.Thm_GlobalTheory_Ggeo_KerShapeD_thetaKernelShapeAtD_ofKer_of_hyp_adapted
-- name    : GlobalTheory.Ggeo.KerShapeD.thetaKernelShapeAtD_ofKer_of_hyp_adapted
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:33:15.018065+00:00
-- url     : https://prove2.me/theorems/a8ab1c37-65d5-52de-923f-8dd675b3264c
-- title:
--   Ker Shape D: theta Kernel Shape At D of Ker of hyp adapted
-- statement:
--   The Ker Shape D construction uses the theta Kernel Shape At D of Ker of hyp adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelDatumThetaSeriesShapeAtDAdaptedBases.lean#L16-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelDatumThetaSeriesShapeAtDAdaptedBases.lean#L16-L42

import Mathlib
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_a2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsStandardBasesLatticeAtPlaceOfAdaptedBasesStatement
import Definitions.hex_41.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AtLinAdaptedCoefEqStandardSeries
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CombOfTied
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ShapeNormalisedThetaCombinationsDualBasesAtDStatement
import Definitions.hex_41.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormDgenEqOne
import Definitions.hex_da.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumThetaSeriesShapeAtDAdaptedBases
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
open GlobalTheory GlobalTheory.Ggeo GlobalTheory.Ggeo.KerShapeD

theorem GlobalTheory.Ggeo.KerShapeD.thetaKernelShapeAtD_ofKer_of_hyp_adapted : GlobalTheory.ThLoc.Inputs → ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D)
    (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), t.Hyp → t.Adapted →
    ∀ ep be sg, OrbitPlaces.ThetaKernelShapeAtD (OrbitPlaces.ofKer (nuRowOK D) t.ent ep be sg) Y := by sorry
