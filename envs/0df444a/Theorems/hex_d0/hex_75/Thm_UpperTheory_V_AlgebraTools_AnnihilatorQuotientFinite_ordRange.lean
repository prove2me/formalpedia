-- Prove2me | Theorems.hex_d0.hex_75.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordRange
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordRange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:07:57.182885+00:00
-- url     : https://prove2.me/theorems/d0757bf1-c2fe-4b8e-a05d-663eb52c766e
-- title:
--   Annihilator Quotient Finite: ord Range
-- statement:
--   The Annihilator Quotient Finite construction uses the ord Range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L103-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L103-L136

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordRange :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {I : Ideal R} [IsHausdorff I M] {U e : Module.End R M}, IsOrdProj I U e → LinearMap.range e = ordPart U ∧ LinearMap.ker e = nilPart I U ∧ IsCompl (ordPart U) (nilPart I U) := by sorry
