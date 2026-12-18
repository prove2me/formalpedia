-- Prove2me | Theorems.hex_d2.hex_fe.Thm_GlobalTheory_LowFilt_exists_isometry_kerIs
-- name    : GlobalTheory.LowFilt.exists_isometry_kerIs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:05:29.59158+00:00
-- url     : https://prove2.me/theorems/d2fe12f1-b38b-589c-b453-7d812f71c0cc
-- title:
--   Low Filt: exists isometry ker Is
-- statement:
--   The Low Filt construction uses the exists isometry ker Is property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsometryKernelCoisotropicMod.lean#L13-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsometryKernelCoisotropicMod.lean#L13-L49

import Mathlib
import Definitions.hex_46.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfIsometryApply
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveModOfSurjectiveModOppositeStatement
import Definitions.hex_e1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearSectionOppositeCongrModStatement
import Definitions.hex_77.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicShearOfAdjointStatement
import Definitions.hex_22.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerModEqOrthogonalRangeShearAddNsmulStatement
import Definitions.hex_c9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsometryExtendingIsotropicShearStatement
import Definitions.hex_b3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsometryKernelCoisotropicMod
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt

theorem GlobalTheory.LowFilt.exists_isometry_kerIs : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H) {X : Type} [AddCommGroup X] [Module (𝓞 E) X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (y : D.La →ₗ[𝓞 E] X) (n N : ℕ), 0 < n → N ∣ n → Cois D y n → ∀ Z Z' : Submodule (𝓞 E) D.La, IsOpp D Z Z' →
    Module.finrank (𝓞 E) Z = Module.finrank (𝓞 E) X →
    (∀ a, (∃ e, y a = N • e) ↔ ∃ b ∈ perp D Z, ∃ e, a = b + N • e) →
    (∀ x, ∃ b ∈ Z', ∃ e, y b = x + n • e) →
    ∃ g : D.La ≃ₗ[𝓞 E] D.La, (∀ a b, D.EF (g a) (g b) = D.EF a b) ∧ (∀ a, ∃ e, g a = a + N • e) ∧
      ∀ a, (∃ e, y (g a) = n • e) ↔ ∃ b ∈ perp D Z, ∃ e, a = b + n • e := by sorry
