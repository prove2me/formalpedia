-- Prove2me | Theorems.hex_56.hex_dc.Thm_GlobalTheory_FieldPair_IsEtTower_poly
-- name    : GlobalTheory.FieldPair.IsEtTower.poly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:53:21.263644+00:00
-- url     : https://prove2.me/theorems/56dcd87e-0467-56fc-afcd-ffb560f945a2
-- title:
--   Is Et Tower: poly
-- statement:
--   The Is Et Tower construction uses the poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L82-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L82-L111

import Mathlib
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]
open PolyTower

theorem GlobalTheory.FieldPair.IsEtTower.poly {c : k →+* K} {R : Subring K} [IsLocalRing R] (h : IsLocModel c R)
    (h' : IsIntegrallyClosed R) (r : ℕ) :
    IsEtTower c R ((topRing R r).subtype.comp ((incl R r).comp (c.codRestrict R h.const_mem)))
      (topRing R r) (incl R r) (sect R r) (coord R r) := by sorry
