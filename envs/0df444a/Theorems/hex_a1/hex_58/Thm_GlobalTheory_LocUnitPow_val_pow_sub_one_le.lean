-- Prove2me | Theorems.hex_a1.hex_58.Thm_GlobalTheory_LocUnitPow_val_pow_sub_one_le
-- name    : GlobalTheory.LocUnitPow.val_pow_sub_one_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:32:58.978918+00:00
-- url     : https://prove2.me/theorems/a158dbb3-e0ca-5318-927c-d75425a682d9
-- title:
--   Loc Unit Pow: val pow sub one le
-- statement:
--   The Loc Unit Pow construction uses the val pow sub one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeCharLocPowEqOneOnLocalUnits.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeCharLocPowEqOneOnLocalUnits.lean#L20-L28

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_af.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharLocPowEqOneOnLocalUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory GlobalTheory.LocUnitPow
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.LocUnitPow.val_pow_sub_one_le {v : HeightOneSpectrum (𝓞 L)} {z : v.adicCompletion L} (hz : Valued.v z = 1) (i : ℕ) :
    Valued.v (z ^ i - 1) ≤ Valued.v (z - 1) := by sorry
