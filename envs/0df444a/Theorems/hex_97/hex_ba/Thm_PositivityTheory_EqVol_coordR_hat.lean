-- Prove2me | Theorems.hex_97.hex_ba.Thm_PositivityTheory_EqVol_coordR_hat
-- name    : PositivityTheory.EqVol.coordR_hat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:17:25.847007+00:00
-- url     : https://prove2.me/theorems/97ba2dd7-9796-5ea7-a28c-51fbe292d48e
-- title:
--   Eq Vol: coord R hat
-- statement:
--   The Eq Vol construction uses the coord R hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/ExistsDualBasis.lean#L167-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/ExistsDualBasis.lean#L167-L186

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

theorem PositivityTheory.EqVol.coordR_hat {Λ : Submodule (𝓞 E) (Fin N → E)} {l : (Fin N → E) →ₗ[F] F} (hl : ∀ x ∈ Λ, ∃ o : 𝓞 F, l x = o)
    {z : Fin N → Adf F E} (hz : z ∈ hatLat F Λ.toAddSubgroup) :
    coordR l _ z ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 F) F := by sorry
