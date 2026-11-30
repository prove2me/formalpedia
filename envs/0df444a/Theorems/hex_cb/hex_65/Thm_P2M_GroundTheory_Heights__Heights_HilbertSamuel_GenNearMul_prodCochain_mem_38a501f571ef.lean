-- Prove2me | Theorems.hex_cb.hex_65.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_prodCochain_mem_38a501f571ef
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_prodCochain_mem_38a501f571ef
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:58:38.780367+00:00
-- url     : https://prove2.me/theorems/cb6506af-49a5-56ef-9092-727903142784
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul prod Cochain mem 38a501f571ef: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul prod Cochain mem 38a501f571ef
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul prod Cochain mem 38a501f571ef construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul prod Cochain mem 38a501f571ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearMul.lean#L233-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearMul.lean#L233-L245

import Mathlib
import Definitions.hex_67.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearMul
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_c5.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearMul
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
  {W : Ideal (MRingOver S ι)}
variable (T : Submonoid (MRingOver S ι))
variable {T}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_prodCochain_mem_38a501f571ef (hW : W ≤ Module.annihilator (MRingOver S ι) M) {𝓜 : (K → ℤ) → Submodule S M}
    (h𝓜 : KH.IsMGraded S ι 𝓜) {d n : K → ℤ} {u : KH.CechC S ι (MRingOver S ι ⧸ W) 0} {z : KH.CechC S ι M 0}
    (hu : u ∈ KH.cechZc ι (KH.quotPart S W) n 0) (hz : z ∈ KH.cechZc ι 𝓜 d 0) :
    prodCochain hW u z ∈ KH.cechZc ι 𝓜 (d + n) 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenNearMul».«prodCochain_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_prodCochain_mem_38a501f571ef
