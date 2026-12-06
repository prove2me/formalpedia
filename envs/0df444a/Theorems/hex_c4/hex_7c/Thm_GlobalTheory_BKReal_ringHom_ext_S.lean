-- Prove2me | Theorems.hex_c4.hex_7c.Thm_GlobalTheory_BKReal_ringHom_ext_S
-- name    : GlobalTheory.BKReal.ringHom_ext_S
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T22:56:49.714288+00:00
-- url     : https://prove2.me/theorems/c47c233f-bd9c-59c7-bfa2-ed12e0b2defe
-- title:
--   BKReal: ring Hom ext S
-- statement:
--   The BKReal construction uses the ring Hom ext S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsSumMonomialAdd.lean#L91-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsSumMonomialAdd.lean#L91-L107

import Mathlib
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsGenIsUnitSub
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_6c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSumMonomialAdd
import Theorems.hex_62.hex_87.Thm_GlobalTheory_BK_A_le_S

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK Filter Topology
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  (l : ℕ) [hl : Fact l.Prime] [NormedAlgebra ℚ_[l] K] (e : ℕ) [NeZero e]
variable {R : Type} [CommRing R]

theorem GlobalTheory.BKReal.ringHom_ext_S (htf : ∀ x : R, (l : R) * x = 0 → x = 0) (hs : ∀ x : R, (∀ n, (l : R) ^ n ∣ x) → x = 0)
    (g g' : S O K e →+* R) (h : ∀ x : A O K, g ⟨x, A_le_S l e x.2⟩ = g' ⟨x, A_le_S l e x.2⟩) : g = g' := by sorry
