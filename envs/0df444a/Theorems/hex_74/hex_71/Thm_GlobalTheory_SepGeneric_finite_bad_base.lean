-- Prove2me | Theorems.hex_74.hex_71.Thm_GlobalTheory_SepGeneric_finite_bad_base
-- name    : GlobalTheory.SepGeneric.finite_bad_base
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:16:04.637323+00:00
-- url     : https://prove2.me/theorems/747195ad-6db8-5511-8095-cd5928040d63
-- title:
--   Sep Generic: finite bad base
-- statement:
--   The Sep Generic construction uses the finite bad base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMemSubmoduleAllCharpolySeparable.lean#L23-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMemSubmoduleAllCharpolySeparable.lean#L23-L45

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_54.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemSubmoduleAllCharpolySeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.SepGeneric

theorem GlobalTheory.SepGeneric.finite_bad_base {K : Type} [Field K] {t : ℕ} (B A : Matrix (Fin t) (Fin t) K)
    (hB : B.charpoly.Separable) : {l : K | ¬ (B + l • A).charpoly.Separable}.Finite := by sorry
