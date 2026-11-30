-- Prove2me | Theorems.hex_ae.hex_cb.Thm_GlobalTheory_CompanionTheory_PlaneSA_ProdSupp_qmap_atPlace_same
-- name    : GlobalTheory.CompanionTheory.PlaneSA.ProdSupp.qmap_atPlace_same
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:21:36.949056+00:00
-- url     : https://prove2.me/theorems/aecb282d-01a7-59e2-887d-0f0b950b2301
-- title:
--   Prod Supp: qmap at Place same
-- statement:
--   The Prod Supp construction uses the qmap at Place same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportProductOverPlaces.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportProductOverPlaces.lean#L39-L41

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_77.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.ProdSupp
variable {F : Type} [Field F] [NumberField F] {d β : F}

theorem GlobalTheory.CompanionTheory.PlaneSA.ProdSupp.qmap_atPlace_same (u : Pl F) (y : Q d β (Kp u)) : qmap (proj u) (atPlace u y) = y := by sorry
