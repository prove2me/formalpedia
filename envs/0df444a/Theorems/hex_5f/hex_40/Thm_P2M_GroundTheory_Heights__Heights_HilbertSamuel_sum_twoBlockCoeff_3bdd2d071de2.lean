-- Prove2me | Theorems.hex_5f.hex_40.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_sum_twoBlockCoeff_3bdd2d071de2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_sum_twoBlockCoeff_3bdd2d071de2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:29:07.029266+00:00
-- url     : https://prove2.me/theorems/5f406433-06db-5c76-acc4-4b34d3de2d19
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel sum two Block Coeff 3bdd2d071de2: P2 M Ground Theory Heights  Heights Hilbert Samuel sum two Block Coeff 3bdd2d071de2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel sum two Block Coeff 3bdd2d071de2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel sum two Block Coeff 3bdd2d071de2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/TwoBlockModel.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/TwoBlockModel.lean#L53-L58

import Mathlib
import Definitions.hex_4a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNestedLattice
import Definitions.hex_cd.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_DoubleBlock
import Definitions.hex_fd.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModel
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
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_sum_twoBlockCoeff_3bdd2d071de2 (I : AllFam) (x x' : Ix κ → Ω) (m m' : ConeMetric ℂ (Ix κ)) (D : ℕ) :
    ∑ i ∈ Finset.range (D + 1), twoBlockCoeff I x x' m m' D i =
      I (Fin 2) (FinTwoTypeFamily κ) (twoBlockIdeal x x') (D + 1) (fun _ => blockLine m' 1) -
        I (Fin 2) (FinTwoTypeFamily κ) (twoBlockIdeal x x') (D + 1) (fun _ => blockLine m 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«sum_twoBlockCoeff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_sum_twoBlockCoeff_3bdd2d071de2
