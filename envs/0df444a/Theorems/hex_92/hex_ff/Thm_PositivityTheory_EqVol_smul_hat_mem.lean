-- Prove2me | Theorems.hex_92.hex_ff.Thm_PositivityTheory_EqVol_smul_hat_mem
-- name    : PositivityTheory.EqVol.smul_hat_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:08:56.769688+00:00
-- url     : https://prove2.me/theorems/92ff15b9-bd8d-53c0-b853-00a1e6b9e7cc
-- title:
--   Eq Vol: smul hat mem
-- statement:
--   The Eq Vol construction uses the smul hat mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/DiagMulVecTmul.lean#L40-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/DiagMulVecTmul.lean#L40-L52

import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_87.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultilinearSubMem
import Definitions.hex_5e.hex_a1.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InclAdInjective
import Definitions.hex_b7.hex_7d.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_CongCompactOpen
import Definitions.hex_e8.hex_28.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisBis
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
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

theorem PositivityTheory.EqVol.smul_hat_mem {Λ : Submodule (𝓞 E) (Fin N → E)} {𝔞 : Ideal (𝓞 E)} {a : 𝓞 E} (ha : a ∈ 𝔞)
    {y : Fin N → Adf F E} (hy : y ∈ hatLat F Λ.toAddSubgroup) :
    inclAd F E a • y ∈ hatLat F (𝔞 • Λ).toAddSubgroup := by sorry
