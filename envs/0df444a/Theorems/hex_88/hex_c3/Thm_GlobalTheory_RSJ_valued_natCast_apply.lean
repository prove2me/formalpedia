-- Prove2me | Theorems.hex_88.hex_c3.Thm_GlobalTheory_RSJ_valued_natCast_apply
-- name    : GlobalTheory.RSJ.valued_natCast_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:24:23.49597+00:00
-- url     : https://prove2.me/theorems/88c3a089-ae4c-5852-9bf3-f4fe9dfb5bb5
-- title:
--   RSJ: valued nat Cast apply
-- statement:
--   The RSJ construction uses the valued nat Cast apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemNatMultipleIntegralFiniteAdelesIffIdealFinite.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemNatMultipleIntegralFiniteAdelesIffIdealFinite.lean#L12-L16

import Mathlib
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_9a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemNatMultipleIntegralFiniteAdelesIffIdealFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RSJ
open IsDedekindDomain.HeightOneSpectrum WithZero

theorem GlobalTheory.RSJ.valued_natCast_apply (E : Type) [Field E] [NumberField E] (N : ℕ)
    (v : HeightOneSpectrum (𝓞 E)) :
    Valued.v ((N : FiniteAdeleRing (𝓞 E) E) v) = v.valuation E (N : E) := by sorry
