-- Prove2me | Theorems.hex_a1.hex_94.Thm_GroundTheory_PAdicHodge_WittVector_teichmullerSeries_coeff
-- name    : GroundTheory.PAdicHodge.WittVector.teichmullerSeries_coeff
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:49:57.751829+00:00
-- url     : https://prove2.me/theorems/a1949a53-47f8-404f-8d25-fcb065fbd687
-- title:
--   Witt Vector: teichmuller Series coeff
-- statement:
--   The Witt Vector construction uses the teichmuller Series coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/KerFontaineThetaCompFrobeniusEquivSymmPow.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/KerFontaineThetaCompFrobeniusEquivSymmPow.lean#L77-L78

import Mathlib
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
import Definitions.hex_cd.hex_07.Def_GroundTheory_PAdicHodge_TiltValuation
import Definitions.hex_7c.hex_cf.Def_GroundTheory_PAdicHodge_KerFontaineThetaCompFrobeniusEquivSymmPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open WittVector
variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]
variable [CharP R p]
omit hp [CharP R p]

theorem GroundTheory.PAdicHodge.WittVector.teichmullerSeries_coeff (a : ℕ → R) (n : ℕ) :
    (WittVector.teichmullerSeries (p := p) a).coeff n = a n ^ p ^ n := by sorry
