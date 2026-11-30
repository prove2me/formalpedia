-- Prove2me | Theorems.hex_91.hex_8d.Thm_GlobalTheory_HermNbr_mem_std
-- name    : GlobalTheory.HermNbr.mem_std
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:22:34.146684+00:00
-- url     : https://prove2.me/theorems/918d3e06-ab8c-529c-9db8-566c938919ca
-- title:
--   Herm Nbr: mem std
-- statement:
--   The Herm Nbr construction uses the mem std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StdPowMemOfLe.lean#L12-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StdPowMemOfLe.lean#L12-L38

import Mathlib
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
import Definitions.hex_ff.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StdPowMemOfLe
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
omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]

theorem GlobalTheory.HermNbr.mem_std {x : Fin r → K} :
    x ∈ Submodule.span O (Set.range (Pi.basisFun K (Fin r))) ↔
      ∀ i, x i ∈ (algebraMap O K).range := by sorry
