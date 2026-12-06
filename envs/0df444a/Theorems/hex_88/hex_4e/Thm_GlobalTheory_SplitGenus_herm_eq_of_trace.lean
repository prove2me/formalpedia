-- Prove2me | Theorems.hex_88.hex_4e.Thm_GlobalTheory_SplitGenus_herm_eq_of_trace
-- name    : GlobalTheory.SplitGenus.herm_eq_of_trace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:47:31.560416+00:00
-- url     : https://prove2.me/theorems/884e3cde-3f1a-5294-8e49-d51d4b7ad6b8
-- title:
--   Split Genus: herm eq of trace
-- statement:
--   The Split Genus construction uses the herm eq of trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/HermitianLatticeSignatureSplitOfIndefinite.lean#L63-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/HermitianLatticeSignatureSplitOfIndefinite.lean#L63-L74

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_7c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitLatticeDatumEverySignatureStatement
import Definitions.hex_fa.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoprimeScaledIsometrySameSignatureStatement
import Definitions.hex_17.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryConjSplitLatticeOfLocalStatement
import Definitions.hex_05.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsotropicOfIndefinite
import Definitions.hex_b8.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TransvectionIdentitiesUnitary
import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LandherrSelfDual
import Definitions.hex_ce.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfIndefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompRat GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SplitGenus
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.SplitGenus.herm_eq_of_trace (G : Matrix (Fin r) (Fin r) E) {ξ : E} (hξ : ξ ≠ 0) {u v u' v' : Fin r → E}
    (h : ∀ a : 𝓞 E, Algebra.trace ℚ E (ξ * FD.herm G (a • u) v) = Algebra.trace ℚ E (ξ * FD.herm G (a • u') v')) :
    FD.herm G u v = FD.herm G u' v' := by sorry
