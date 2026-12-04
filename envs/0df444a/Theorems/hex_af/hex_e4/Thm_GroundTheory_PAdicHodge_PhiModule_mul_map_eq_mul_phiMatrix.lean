-- Prove2me | Theorems.hex_af.hex_e4.Thm_GroundTheory_PAdicHodge_PhiModule_mul_map_eq_mul_phiMatrix
-- name    : GroundTheory.PAdicHodge.PhiModule.mul_map_eq_mul_phiMatrix
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:46:26.214153+00:00
-- url     : https://prove2.me/theorems/afe485da-5245-5de4-9909-6c808a14f3b5
-- title:
--   Phi Module: mul map eq mul phi Matrix
-- statement:
--   The Phi Module construction uses the mul map eq mul phi Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L360-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L360-L379

import Mathlib
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Module
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
open Matrix
variable {ψ : Robba K →+* Robba K} {Q : ℕ}
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M] [Module.Free (Robba K) M]
  [Module.Finite (Robba K) M]

theorem GroundTheory.PAdicHodge.PhiModule.mul_map_eq_mul_phiMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {Ψ : M →ₛₗ[ψ] M} (b : Basis ι (Robba K) M) {N : Submodule (Robba K) M}
    (h : IsStable Ψ N) (bN : Basis κ (Robba K) N) :
    phiMatrix b Ψ * (Matrix.of fun i j => b.repr (bN j : M) i).map ψ =
      (Matrix.of fun i j => b.repr (bN j : M) i) * phiMatrix bN (restrict Ψ N h) := by sorry
