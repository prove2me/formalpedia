-- Prove2me | Theorems.hex_58.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmISymm_proof_f3a2db15a089
-- name    : P2M_GroundTheory_Heights__Heights_Inter_ThmISymm_proof_f3a2db15a089
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T15:47:22.651631+00:00
-- url     : https://prove2.me/theorems/5808ef11-9ce6-5860-a3c0-e6cf3c620e00
-- title:
--   P2 M Ground Theory Heights  Heights Inter Thm ISymm proof f3a2db15a089: P2 M Ground Theory Heights  Heights Inter Thm ISymm proof f3a2db15a089
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Thm ISymm proof f3a2db15a089 construction uses the P2 M Ground Theory Heights  Heights Inter Thm ISymm proof f3a2db15a089 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PThmISymm.lean#L230-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PThmISymm.lean#L230-L289

import Mathlib
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_3d.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsWellDefined
import Definitions.hex_ac.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ThmIExistsFamily
import Definitions.hex_80.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChoice
import Definitions.hex_ea.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotLtLtOfMemMinimalPrimes
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_6a.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmISymm
import Theorems.hex_0d.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Inter_Choice_proof_b4a801d6f1d4
import Theorems.hex_b8.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Inter_Swap_proof_52864963d80c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Inter_ThmISymm_proof_f3a2db15a089 (hSwap : Swap.Statement) (hRS : RPositionAdd.Statement) (hFC : FibreCompStatement)
    (hEU : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      ReciprocityTheory.ChartRestriction.G.AI.I1.ExistsUniqueStatement (ZMod p) ι)
    (hSy : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      ReciprocityTheory.ChartRestriction.G.AI.I1.SymmStatement (ZMod p) ι)
    (hGN : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      ReciprocityTheory.ChartRestriction.G.AI.I1.GeoNumStatement ι) :
    ThmISymm.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«ThmISymm».«proof» := P2M_GroundTheory_Heights__Heights_Inter_ThmISymm_proof_f3a2db15a089
