-- Prove2me | Theorems.hex_96.hex_4a.Thm_GlobalTheory_LocUnitPow_loc_pow_eq_one
-- name    : GlobalTheory.LocUnitPow.loc_pow_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:33:00.395955+00:00
-- url     : https://prove2.me/theorems/964adb1f-a6dd-5100-805b-995b6c10020e
-- title:
--   Loc Unit Pow: loc pow eq one
-- statement:
--   The Loc Unit Pow construction uses the loc pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeCharLocPowEqOneOnLocalUnits.lean#L59-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeCharLocPowEqOneOnLocalUnits.lean#L59-L101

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

theorem GlobalTheory.LocUnitPow.loc_pow_eq_one : ∀ (L : Type) [Field L] [NumberField L] (χ : Formalism.L2.Host.HChar L) (v : HeightOneSpectrum (𝓞 L))
    (x : (v.adicCompletion L)ˣ), Formalism.L2.Host.IsUnitAt v x → ∃ m : ℕ, 0 < m ∧ χ.loc v x ^ m = 1 := by sorry
