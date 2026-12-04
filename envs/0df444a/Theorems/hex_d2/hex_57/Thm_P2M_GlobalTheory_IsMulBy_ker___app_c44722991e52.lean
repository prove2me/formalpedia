-- Prove2me | Theorems.hex_d2.hex_57.Thm_P2M_GlobalTheory_IsMulBy_ker___app_c44722991e52
-- name    : P2M_GlobalTheory_IsMulBy_ker___app_c44722991e52
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:42:30.668145+00:00
-- url     : https://prove2.me/theorems/d257e1fb-7cb8-5826-8069-c28897fd516f
-- title:
--   P2 M Global Theory Is Mul By ker   app c44722991e52: P2 M Global Theory Is Mul By ker   app c44722991e52
-- statement:
--   The P2 M Global Theory Is Mul By ker   app c44722991e52 construction uses the P2 M Global Theory Is Mul By ker   app c44722991e52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean#L185-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean#L185-L221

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
variable {X : Scheme.{0}} {L : LB X} {F G : X.Modules}

theorem P2M_GlobalTheory_IsMulBy_ker___app_c44722991e52 [F.IsQuasicoherent] {φ : G ⟶ F} {s : L.Sec} (H : IsMulBy φ s)
    (hL : L.IsLB) (W : X.affineOpens) :
    LinearMap.ker (appLinear (cokernel.π φ) W.1) = (secIdeal hL s).ideal W • ⊤ := by sorry

alias «GlobalTheory».«IsMulBy».«ker_π_app» := P2M_GlobalTheory_IsMulBy_ker___app_c44722991e52
