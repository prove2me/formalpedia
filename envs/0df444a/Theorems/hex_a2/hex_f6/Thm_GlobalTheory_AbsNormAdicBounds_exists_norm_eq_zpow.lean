-- Prove2me | Theorems.hex_a2.hex_f6.Thm_GlobalTheory_AbsNormAdicBounds_exists_norm_eq_zpow
-- name    : GlobalTheory.AbsNormAdicBounds.exists_norm_eq_zpow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:09:00.896055+00:00
-- url     : https://prove2.me/theorems/a2f6bef4-cffb-5ba8-9a8a-cceb4d35fea3
-- title:
--   Abs Norm Adic Bounds: exists norm eq zpow
-- statement:
--   The Abs Norm Adic Bounds construction uses the exists norm eq zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsNatMulNormLeOne.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsNatMulNormLeOne.lean#L11-L16

import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_72.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNatMulNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.AbsNormAdicBounds
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.AbsNormAdicBounds.exists_norm_eq_zpow (y : v.adicCompletion F) (hy : y ≠ 0) :
    ∃ k : ℤ, ‖y‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ k := by sorry
