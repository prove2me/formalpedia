-- Prove2me | Theorems.hex_53.hex_11.Thm_GlobalTheory_SW_Coinv_exists_pairing
-- name    : GlobalTheory.SW.Coinv.exists_pairing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:46:30.693125+00:00
-- url     : https://prove2.me/theorems/531184d4-c631-57fa-8195-bf8db52fbdbe
-- title:
--   Coinv: exists pairing
-- statement:
--   The Coinv construction uses the exists pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaTestFunctionNoCoinvariantsIsotropic.lean#L144-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaTestFunctionNoCoinvariantsIsotropic.lean#L144-L214

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_83.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_NeBotOfNorm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_09.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructurePropertiesStatement
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_11.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaTestFunctionNoCoinvariantsIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical nonZeroDivisors
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Coinv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n g : ℕ} {X : Data E r}

theorem GlobalTheory.SW.Coinv.exists_pairing (D : Level X) (hn : r ≤ n) (hX : SelfD X X.Λ) {M : ℕ}
    (hM : (M : 𝓞 E) ∈ D.𝔪) {ξ : Fin r → E} (hξ : ξ ≠ 0) {L : Lt E r} (hL : L ∈ D.lats)
    {Λ : Lt E n} (hΛ : Λ ∈ Vset E n M) {y : Matrix (Fin n) (Fin r) E} (hy : D.dat hn y ≠ 0) :
    ∃ v : Fin n → E, vecMulVec v ξ ∈ tens Λ (D.sh L) ∧
      ¬∃ m : ℤ, ∑ k, EF X (vecMulVec v ξ k) (y k) = m := by sorry
