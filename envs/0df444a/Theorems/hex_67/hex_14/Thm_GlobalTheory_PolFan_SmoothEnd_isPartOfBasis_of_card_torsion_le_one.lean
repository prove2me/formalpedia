-- Prove2me | Theorems.hex_67.hex_14.Thm_GlobalTheory_PolFan_SmoothEnd_isPartOfBasis_of_card_torsion_le_one
-- name    : GlobalTheory.PolFan.SmoothEnd.isPartOfBasis_of_card_torsion_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:47:17.12219+00:00
-- url     : https://prove2.me/theorems/67145b49-3275-52b0-8111-f30f7dc85e9f
-- title:
--   Smooth End: is Part Of Basis of card torsion le one
-- statement:
--   The Smooth End construction uses the is Part Of Basis of card torsion le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSmoothAdmissibleFanOfCellMultOneCMField.lean#L239-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSmoothAdmissibleFanOfCellMultOneCMField.lean#L239-L280

import Mathlib
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_44.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumMulEqOfSumToRealEq
import Definitions.hex_2e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictFaceOfSmoothConePolyhedralFanStatement
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.SmoothEnd

theorem GlobalTheory.PolFan.SmoothEnd.isPartOfBasis_of_card_torsion_le_one : ∀ (L : Type) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L] (m : ℕ) (v : Fin m → L), LinearIndependent ℤ v → Nat.card (Submodule.torsion ℤ (L ⧸ Submodule.span ℤ (Set.range v))) ≤ 1 → IsPartOfBasis v := by sorry
