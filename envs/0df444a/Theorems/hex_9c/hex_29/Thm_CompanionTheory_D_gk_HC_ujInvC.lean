-- Prove2me | Theorems.hex_9c.hex_29.Thm_CompanionTheory_D_gk_HC_ujInvC
-- name    : CompanionTheory.D.gk.HC.ujInvC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:10:34.793196+00:00
-- url     : https://prove2.me/theorems/9c29be3f-a8ac-55b7-87a5-23c74f8f158a
-- title:
--   HC: uj Inv C
-- statement:
--   The HC construction uses the uj Inv C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/SmoothVectors/SobolevApproximation/PCDense.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/SmoothVectors/SobolevApproximation/PCDense.lean#L21-L24

import Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Definitions.hex_f3.hex_e1.Def_Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_SobApproxHolds
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_35.hex_af.Def_Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_PCDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
open scoped ComplexOrder
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH (GrpData URep GKMod)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} (ε : Fin n → Bool)

theorem CompanionTheory.D.gk.HC.ujInvC {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ Formalism.MainNotions.S.UJset ε) :
    (Formalism.REAL.Jm ε * gᴴ * Formalism.REAL.Jm ε) * g = 1 := by sorry
