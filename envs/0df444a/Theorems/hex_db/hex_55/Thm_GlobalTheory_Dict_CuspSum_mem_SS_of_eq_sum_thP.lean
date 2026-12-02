-- Prove2me | Theorems.hex_db.hex_55.Thm_GlobalTheory_Dict_CuspSum_mem_SS_of_eq_sum_thP
-- name    : GlobalTheory.Dict.CuspSum.mem_SS_of_eq_sum_thP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T12:13:25.260149+00:00
-- url     : https://prove2.me/theorems/db550d38-b794-5173-a24a-c9106727f610
-- title:
--   Cusp Sum: mem SS of eq sum th P
-- statement:
--   The Cusp Sum construction uses the mem SS of eq sum th P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MemSSOfEqSumThP.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MemSSOfEqSumThP.lean#L16-L28

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_6f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsExpansionOfRowHighest
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MemSSOfEqSumThP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.CuspSum

theorem GlobalTheory.Dict.CuspSum.mem_SS_of_eq_sum_thP : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g q0 : ℕ) (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ (k : X.Ψ → Fin q0 → ℕ) (k' : X.Ψ → Fin X.p0 → ℕ), ((∃ τ, ∃ i : Fin q0, i.val + 1 = q0 ∧ 1 ≤ k τ i) ∨ q0 = 0) → ∀ (J : Type) [Fintype J] (φ : J → TF n g) (P : J → Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)), (∀ j, IsSB (φ j)) → (∀ j, P j ∈ Harm.rowHighest ℂ k k') → ∀ Q : Frame X.Ψ r → ℂ, (∀ x ∈ X.dom, Q x = ∑ j, thP X hr bas idx (φ j) (P j) x) → (∀ ga ∈ X.Γ, ∀ x ∈ X.dom, Q (lact ga x) = X.χ (wtOf X hr k k' n) ga * Q x) → Q ∈ X.SS (wtOf X hr k k' n) := by sorry
