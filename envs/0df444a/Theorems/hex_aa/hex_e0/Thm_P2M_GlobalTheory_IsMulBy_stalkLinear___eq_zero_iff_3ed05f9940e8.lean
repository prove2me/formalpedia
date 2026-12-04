-- Prove2me | Theorems.hex_aa.hex_e0.Thm_P2M_GlobalTheory_IsMulBy_stalkLinear___eq_zero_iff_3ed05f9940e8
-- name    : P2M_GlobalTheory_IsMulBy_stalkLinear___eq_zero_iff_3ed05f9940e8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:15:41.419215+00:00
-- url     : https://prove2.me/theorems/aae03bf7-c05e-571c-a96d-32dd52218b8a
-- title:
--   P2 M Global Theory Is Mul By stalk Linear   eq zero iff 3ed05f9940e8: P2 M Global Theory Is Mul By stalk Linear   eq zero iff 3ed05f9940e8
-- statement:
--   The P2 M Global Theory Is Mul By stalk Linear   eq zero iff 3ed05f9940e8 construction uses the P2 M Global Theory Is Mul By stalk Linear   eq zero iff 3ed05f9940e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean#L116-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean#L116-L120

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
open GlobalTheory.IsMulBy
variable {φ : G ⟶ F} {s : L.Sec}

theorem P2M_GlobalTheory_IsMulBy_stalkLinear___eq_zero_iff_3ed05f9940e8 (H : IsMulBy φ s) (i : L.ι) {x : X} (hx : x ∈ L.U i)
    (t : (F.presheaf.stalk x :)) :
    stalkLinear (cokernel.π φ) x t = 0 ↔ ∃ u, X.presheaf.germ _ x hx (s.f i) • u = t := by sorry

alias «GlobalTheory».«IsMulBy».«stalkLinear_π_eq_zero_iff» := P2M_GlobalTheory_IsMulBy_stalkLinear___eq_zero_iff_3ed05f9940e8
