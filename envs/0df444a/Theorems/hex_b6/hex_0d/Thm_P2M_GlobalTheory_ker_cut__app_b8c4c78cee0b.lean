-- Prove2me | Theorems.hex_b6.hex_0d.Thm_P2M_GlobalTheory_ker_cut__app_b8c4c78cee0b
-- name    : P2M_GlobalTheory_ker_cut__app_b8c4c78cee0b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:07.647089+00:00
-- url     : https://prove2.me/theorems/b60ddd6c-e487-5ae3-bd08-4cda2742e385
-- title:
--   P2 M Global Theory ker cut  app b8c4c78cee0b: P2 M Global Theory ker cut  app b8c4c78cee0b
-- statement:
--   The P2 M Global Theory ker cut  app b8c4c78cee0b construction uses the P2 M Global Theory ker cut  app b8c4c78cee0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean#L347-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean#L347-L349

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
variable {X : Scheme.{0}} {L : LB X} (F : X.Modules) (hL : L.IsLB) (s : L.Sec)

theorem P2M_GlobalTheory_ker_cut__app_b8c4c78cee0b [F.IsQuasicoherent] (W : X.affineOpens) :
    LinearMap.ker (appLinear (cutπ F hL s) W.1) = (secIdeal hL s).ideal W • ⊤ := by sorry

alias «GlobalTheory».«ker_cutπ_app» := P2M_GlobalTheory_ker_cut__app_b8c4c78cee0b
