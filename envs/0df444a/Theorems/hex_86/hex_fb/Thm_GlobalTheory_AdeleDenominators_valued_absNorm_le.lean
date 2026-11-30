-- Prove2me | Theorems.hex_86.hex_fb.Thm_GlobalTheory_AdeleDenominators_valued_absNorm_le
-- name    : GlobalTheory.AdeleDenominators.valued_absNorm_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:12:40.029127+00:00
-- url     : https://prove2.me/theorems/86fbe10e-f7ea-5755-8e11-6b559ac43d75
-- title:
--   Adele Denominators: valued abs Norm le
-- statement:
--   The Adele Denominators construction uses the valued abs Norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NatCastMulApply.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NatCastMulApply.lean#L17-L26

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_22.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.AdeleDenominators
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.AdeleDenominators.valued_absNorm_le (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v ((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion F) ≤ WithZero.exp (-1 : ℤ) := by sorry
