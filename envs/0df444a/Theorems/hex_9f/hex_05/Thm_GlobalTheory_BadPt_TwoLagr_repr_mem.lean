-- Prove2me | Theorems.hex_9f.hex_05.Thm_GlobalTheory_BadPt_TwoLagr_repr_mem
-- name    : GlobalTheory.BadPt.TwoLagr.repr_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:34:58.869302+00:00
-- url     : https://prove2.me/theorems/9f05d7f1-d48d-5d86-907e-eab3ee9aa291
-- title:
--   Two Lagr: repr mem
-- statement:
--   The Two Lagr construction uses the repr mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedLatticeLagrangianSymplectic.lean#L174-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedLatticeLagrangianSymplectic.lean#L174-L188

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_6a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedLatticeLagrangianSymplectic
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.BadPt
open GlobalTheory.BadPt.TwoLagr
open Module
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type*} [AddCommGroup H] [Module K H] [Module R H] [IsScalarTower R K H]
  [Module.Finite K H] {β : LinearMap.BilinForm K H}
omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Module.Finite K H]

theorem GlobalTheory.BadPt.TwoLagr.repr_mem {ι : Type} (e : Basis ι K H) {x : H} (hx : x ∈ Submodule.span R (Set.range e)) (i : ι) :
    e.repr x i ∈ (1 : Submodule R K) := by sorry
