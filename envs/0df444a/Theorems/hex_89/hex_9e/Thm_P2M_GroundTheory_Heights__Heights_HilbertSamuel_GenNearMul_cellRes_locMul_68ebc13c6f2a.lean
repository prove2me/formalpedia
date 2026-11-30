-- Prove2me | Theorems.hex_89.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_cellRes_locMul_68ebc13c6f2a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_cellRes_locMul_68ebc13c6f2a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:58:53.292331+00:00
-- url     : https://prove2.me/theorems/899ef2a6-a0a7-57d9-95ea-93b62cc5e28a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul cell Res loc Mul 68ebc13c6f2a: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul cell Res loc Mul 68ebc13c6f2a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul cell Res loc Mul 68ebc13c6f2a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul cell Res loc Mul 68ebc13c6f2a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearMul.lean#L105-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearMul.lean#L105-L117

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_cellRes_locMul_68ebc13c6f2a (hW : W ≤ Module.annihilator (MRingOver S ι) M) {J I : ∀ k, Finset (ι k)}
    (x : LocalizedModule (KH.cellMon S J) (MRingOver S ι ⧸ W)) (y : LocalizedModule (KH.cellMon S J) M) :
    KH.cellRes S M J I (locMul _ hW x y) =
      locMul _ hW (KH.cellRes S (MRingOver S ι ⧸ W) J I x) (KH.cellRes S M J I y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenNearMul».«cellRes_locMul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_cellRes_locMul_68ebc13c6f2a
