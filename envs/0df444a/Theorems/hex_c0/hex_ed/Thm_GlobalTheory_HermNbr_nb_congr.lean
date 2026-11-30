-- Prove2me | Theorems.hex_c0.hex_ed.Thm_GlobalTheory_HermNbr_nb_congr
-- name    : GlobalTheory.HermNbr.nb_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:15:35.094962+00:00
-- url     : https://prove2.me/theorems/c0edd9a6-68b3-4618-b90e-530620858b35
-- title:
--   Herm Nbr: nb congr
-- statement:
--   The Herm Nbr construction uses the nb congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitMulMemIff.lean#L118-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitMulMemIff.lean#L118-L129

import Mathlib
import Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerpEqPerpNb
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}

theorem GlobalTheory.HermNbr.nb_congr {cK : K ≃+* K} {J : Matrix (Fin r) (Fin r) K} {L : Submodule O (Fin r → K)}
    {v1 v2 : Fin r → K} (hp : perp cK J L v1 = perp cK J L v2) (h : v2 - v1 ∈ perp cK J L v1) :
    nb cK J L v1 = nb cK J L v2 := by sorry
