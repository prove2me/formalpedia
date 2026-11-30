-- Prove2me | Theorems.hex_78.hex_11.Thm_GlobalTheory_Semicont_free_of_finite_of_isTorsionFree
-- name    : GlobalTheory.Semicont.free_of_finite_of_isTorsionFree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:50:01.689279+00:00
-- url     : https://prove2.me/theorems/781183ce-7779-51e2-b943-0dbdbcb2ffcf
-- title:
--   Semicont: free of finite of is Torsion Free
-- statement:
--   The Semicont construction uses the free of finite of is Torsion Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L342-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L342-L346

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open GlobalTheory.Semicont
variable {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R] {M₀ M₁ : Type*}
  [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
variable (R)

theorem GlobalTheory.Semicont.free_of_finite_of_isTorsionFree (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.IsTorsionFree R M] : Module.Free R M := by sorry
