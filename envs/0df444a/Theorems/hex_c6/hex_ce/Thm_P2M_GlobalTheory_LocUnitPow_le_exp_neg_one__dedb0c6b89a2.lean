-- Prove2me | Theorems.hex_c6.hex_ce.Thm_P2M_GlobalTheory_LocUnitPow_le_exp_neg_one__dedb0c6b89a2
-- name    : P2M_GlobalTheory_LocUnitPow_le_exp_neg_one__dedb0c6b89a2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:17.491365+00:00
-- url     : https://prove2.me/theorems/c6ce50ca-67a7-55b4-ba6c-a88b2ccb25ab
-- title:
--   P2 M Global Theory Loc Unit Pow le exp neg one  dedb0c6b89a2: P2 M Global Theory Loc Unit Pow le exp neg one  dedb0c6b89a2
-- statement:
--   The P2 M Global Theory Loc Unit Pow le exp neg one  dedb0c6b89a2 construction uses the P2 M Global Theory Loc Unit Pow le exp neg one  dedb0c6b89a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeCharLocPowEqOneOnLocalUnits.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeCharLocPowEqOneOnLocalUnits.lean#L12-L18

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

theorem P2M_GlobalTheory_LocUnitPow_le_exp_neg_one__dedb0c6b89a2 {γ : WithZero (Multiplicative ℤ)} (h : γ < 1) : γ ≤ WithZero.exp (-1 : ℤ) := by sorry

alias «GlobalTheory».«LocUnitPow».«le_exp_neg_one'» := P2M_GlobalTheory_LocUnitPow_le_exp_neg_one__dedb0c6b89a2
