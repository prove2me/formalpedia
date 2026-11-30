-- Prove2me | Theorems.hex_be.hex_92.Thm_PositivityTheory_EqVol_exists_dualBasis
-- name    : PositivityTheory.EqVol.exists_dualBasis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:17:25.775632+00:00
-- url     : https://prove2.me/theorems/be928239-71a5-5630-ac8e-295c1e758264
-- title:
--   Eq Vol: exists dual Basis
-- statement:
--   The Eq Vol construction uses the exists dual Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/ExistsDualBasis.lean#L13-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/ExistsDualBasis.lean#L13-L82

import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_ExistsDualBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}

theorem PositivityTheory.EqVol.exists_dualBasis {Λ : Submodule (𝓞 E) (Fin N → E)} (h : IsLat Λ) :
    ∃ (k : ℕ) (y : Fin k → Fin N → E) (l : Fin k → (Fin N → E) →ₗ[F] F), (∀ j, y j ∈ Λ) ∧
      (∀ j, ∀ x ∈ Λ, ∃ o : 𝓞 F, l j x = o) ∧ ∀ x, x = ∑ j, l j x • y j := by sorry
