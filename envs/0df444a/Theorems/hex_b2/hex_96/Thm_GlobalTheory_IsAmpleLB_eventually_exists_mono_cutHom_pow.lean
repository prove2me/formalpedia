-- Prove2me | Theorems.hex_b2.hex_96.Thm_GlobalTheory_IsAmpleLB_eventually_exists_mono_cutHom_pow
-- name    : GlobalTheory.IsAmpleLB.eventually_exists_mono_cutHom_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:24:50.151241+00:00
-- url     : https://prove2.me/theorems/b296d13f-3226-5880-9e17-7cebfa4e62ed
-- title:
--   Is Ample LB: eventually exists mono cut Hom pow
-- statement:
--   The Is Ample LB construction uses the eventually exists mono cut Hom pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean#L559-L564
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean#L559-L564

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
open CechPic
variable {X : Scheme.{0}} {L M : LB X} [IsLocallyNoetherian X]

theorem GlobalTheory.IsAmpleLB.eventually_exists_mono_cutHom_pow (h : IsAmpleLB L) (F : X.Modules)
    [IsFiniteQC F] :
    ∀ᶠ n : ℕ in atTop, ∃ t : (lbPow L n).Sec, Mono (cutHom F (isLB_lbPow h.isLB n) t) := by sorry
