-- Prove2me | Theorems.hex_b0.hex_53.Thm_PI_LatLocGlob_Proof_mem_loc_of_smul
-- name    : PI.LatLocGlob.Proof.mem_loc_of_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T05:34:04.517682+00:00
-- url     : https://prove2.me/theorems/b0531e02-3cff-4949-b62b-184f5db33fb5
-- title:
--   Proof: mem loc of smul
-- statement:
--   The Proof construction uses the mem loc of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalGlobalLattice/ExistsSmulMemOfLocal.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalGlobalLattice/ExistsSmulMemOfLocal.lean#L41-L44

import Definitions.hex_bd.hex_81.Def_Formalism_PeriodIntegrals_LatLocGlob
import Definitions.hex_01.hex_ea.Def_Lemmata_GeneralBFactThirdBisAlt_Imports
import Definitions.hex_e3.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGlobalLattice_ExistsSmulMemOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LatLocGlob PI.LatLocGlob.Proof
open PI.LatLocGlob
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

theorem PI.LatLocGlob.Proof.mem_loc_of_smul {p : Ideal R} (hp : p.IsPrime) {N : Submodule R V} {u : R} {y : V}
    (hu : u ∉ p) (h : u • y ∈ loc p N) : y ∈ loc p N := by sorry
