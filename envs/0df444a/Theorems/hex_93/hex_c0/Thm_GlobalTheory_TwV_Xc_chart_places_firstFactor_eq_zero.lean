-- Prove2me | Theorems.hex_93.hex_c0.Thm_GlobalTheory_TwV_Xc_chart_places_firstFactor_eq_zero
-- name    : GlobalTheory.TwV.Xc.chart_places_firstFactor_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T22:50:29.301824+00:00
-- url     : https://prove2.me/theorems/93c0b486-2ed3-5365-94c4-cad97d4154e6
-- title:
--   Xc: chart places first Factor eq zero
-- statement:
--   The Xc construction uses the chart places first Factor eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepChartsPlacesFirstFactorEqStepZero.lean#L10-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepChartsPlacesFirstFactorEqStepZero.lean#L10-L28

import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_9c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicRingEquivEqSelf
import Definitions.hex_92.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepChartsPlacesFirstFactorEqStepZero
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc
set_option maxHeartbeats 4000000

theorem GlobalTheory.TwV.Xc.chart_places_firstFactor_eq_zero :
    Sites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S =>
      ∀ j (hj : j + 1 ≤ D.R.m) (β : (I.at' j hj).st.Ch) v, ((I.at' j hj).st.loc β).pl v = (A0 J).pl v ∧
        ∀ x, phiA ((I.at' j hj).st.loc β) v x = phiA (A0 J) v x) := by sorry
