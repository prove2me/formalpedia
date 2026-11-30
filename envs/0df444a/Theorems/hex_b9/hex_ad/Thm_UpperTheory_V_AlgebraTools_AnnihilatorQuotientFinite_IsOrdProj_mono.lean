-- Prove2me | Theorems.hex_b9.hex_ad.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_IsOrdProj_mono
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.IsOrdProj.mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:12:38.590712+00:00
-- url     : https://prove2.me/theorems/b9ad3505-31d3-4910-b054-ef07b1aab4e8
-- title:
--   Is Ord Proj: mono
-- statement:
--   The Is Ord Proj construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/IsOrdProjZeroOfIsNilpotent.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/IsOrdProjZeroOfIsNilpotent.lean#L63-L66

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.IsOrdProj.mono {I J : Ideal R} (hIJ : I ≤ J) {U e : Module.End R M} (h : IsOrdProj I U e) :
    IsOrdProj J U e := by sorry
