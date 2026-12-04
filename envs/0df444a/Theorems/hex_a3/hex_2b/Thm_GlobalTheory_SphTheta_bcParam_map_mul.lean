-- Prove2me | Theorems.hex_a3.hex_2b.Thm_GlobalTheory_SphTheta_bcParam_map_mul
-- name    : GlobalTheory.SphTheta.bcParam_map_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:07:41.189306+00:00
-- url     : https://prove2.me/theorems/a32b0867-8785-5fe0-bf7f-b3d5065d6ec7
-- title:
--   Sph Theta: bc Param map mul
-- statement:
--   The Sph Theta construction uses the bc Param map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BaseChangeThetaLiftSatakeParameterEqAddSegment.lean#L85-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BaseChangeThetaLiftSatakeParameterEqAddSegment.lean#L85-L92

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_3e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseChangeThetaLiftSatakeParameterEqAddSegment
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SphTheta
open GlobalTheory.LGrp (bcParam)

theorem GlobalTheory.SphTheta.bcParam_map_mul (c : ℂˣ) (N : ℕ) (γ : Fin (N / 2) → ℂˣ) :
    (bcParam N γ).map (fun x => c * x) =
      ∑ i, ({c * γ i, c * (γ i)⁻¹} : Multiset ℂˣ) + Multiset.replicate (N % 2) c := by sorry
