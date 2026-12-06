-- Prove2me | Theorems.hex_a9.hex_68.Thm_GlobalTheory_SplitGenus_split_of_scaled
-- name    : GlobalTheory.SplitGenus.split_of_scaled
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:09:00.137759+00:00
-- url     : https://prove2.me/theorems/a9680e1c-5077-5f79-b78a-011fd0deb0cc
-- title:
--   Split Genus: split of scaled
-- statement:
--   The Split Genus construction uses the split of scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/HermitianLatticeSignatureSplitOfIndefinite.lean#L161-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/HermitianLatticeSignatureSplitOfIndefinite.lean#L161-L198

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
variable {H : Host E}

theorem GlobalTheory.SplitGenus.split_of_scaled (D D₀ : Datum H) (hp : D₀.p = D.p) (hq : D₀.q = D.q) (Lp Lm : Submodule (𝓞 E) D₀.La)
    (ho : ∀ a ∈ Lp, ∀ b ∈ Lm, D₀.EF a b = 0) (rp : Module.finrank (𝓞 E) Lp = D₀.p)
    (rm : Module.finrank (𝓞 E) Lm = D₀.q) (sp : ∀ a ∈ Lp, a ≠ 0 → 0 < H.rt0.im * D₀.EF (H.rt • a) a)
    (sm : ∀ a ∈ Lm, a ≠ 0 → H.rt0.im * D₀.EF (H.rt • a) a < 0) (N : ℕ) (hN : 0 < N) (g : D.La →ₗ[𝓞 E] D₀.La)
    (hg : Function.Injective g) (hE : ∀ x y, D₀.EF (g x) (g y) = (N : ℤ) ^ 2 * D.EF x y)
    (hs : ∀ x, ∃ a, g a ∈ Lp ∧ g (x - a) ∈ Lm) : SplitLat D := by sorry
