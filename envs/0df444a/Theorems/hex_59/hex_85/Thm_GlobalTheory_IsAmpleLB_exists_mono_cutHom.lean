-- Prove2me | Theorems.hex_59.hex_85.Thm_GlobalTheory_IsAmpleLB_exists_mono_cutHom
-- name    : GlobalTheory.IsAmpleLB.exists_mono_cutHom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:14:58.849277+00:00
-- url     : https://prove2.me/theorems/5985bf2d-0ad9-52d6-9ff1-543494482f8e
-- title:
--   Is Ample LB: exists mono cut Hom
-- statement:
--   The Is Ample LB construction uses the exists mono cut Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean#L485-L491
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean#L485-L491

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow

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
variable {X : Scheme.{0}} {L : LB X} {k : Type v} [Field k] [Infinite k] [Algebra k Γ(X, ⊤)]
variable [AlgebraicGeometry.IsNoetherian X] (F : X.Modules) [IsFiniteQC F]
omit [AlgebraicGeometry.IsNoetherian X]

theorem GlobalTheory.IsAmpleLB.exists_mono_cutHom [IsLocallyNoetherian X] (h : IsAmpleLB L) :
    ∃ n, 1 ≤ n ∧ ∃ s : (lbPow L n).Sec, Mono (cutHom F (isLB_lbPow h.isLB n) s) ∧
      IsAffineOpen (nonzeroLocus s) := by sorry
