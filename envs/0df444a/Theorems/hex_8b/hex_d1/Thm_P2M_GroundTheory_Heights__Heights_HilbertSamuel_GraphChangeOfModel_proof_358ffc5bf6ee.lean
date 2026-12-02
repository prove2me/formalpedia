-- Prove2me | Theorems.hex_8b.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphChangeOfModel_proof_358ffc5bf6ee
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphChangeOfModel_proof_358ffc5bf6ee
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T16:56:01.291152+00:00
-- url     : https://prove2.me/theorems/8bd1dd63-dd18-5afd-8615-59fd92e037c1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Graph Change Of Model proof 358ffc5bf6ee: P2 M Ground Theory Heights  Heights Hilbert Samuel Graph Change Of Model proof 358ffc5bf6ee
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Graph Change Of Model proof 358ffc5bf6ee construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Graph Change Of Model proof 358ffc5bf6ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGraphChangeOfModel.lean#L39-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGraphChangeOfModel.lean#L39-L62

import Mathlib
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_3d.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChangeOfModel
import Definitions.hex_00.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGraphChangeOfModel
import Definitions.hex_0d.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGraphIsometricForms
import Definitions.hex_2c.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGraphChangeOfModel
import Theorems.hex_f3.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjectivePoint_proof_8635eeb8fcd1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GraphChangeOfModel IndefiniteRowSideFullHecke.Inter

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphChangeOfModel_proof_358ffc5bf6ee (hAI3 : Inter.PushforwardArithIntersection.Statement) (hGr : GraphStatement)
    (hGF : GenFibreExistsStatement)
    (hEU : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      ExistsUniqueStatement F ι)
    (hIso : IsomInvariance.Statement) (hGI : GraphIsometricForms.Statement) : GraphChangeOfModel.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GraphChangeOfModel».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphChangeOfModel_proof_358ffc5bf6ee
