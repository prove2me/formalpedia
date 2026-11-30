-- Prove2me | Theorems.hex_8c.hex_f8.Thm_LateralTheory_E_LeafExcPf_LeafConePush_of
-- name    : LateralTheory.E.LeafExcPf.LeafConePush_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:09:01.030232+00:00
-- url     : https://prove2.me/theorems/8cf83a20-4b49-5762-a780-caf066ca2f62
-- title:
--   Leaf Exc Pf: Leaf Cone Push of
-- statement:
--   The Leaf Exc Pf construction uses the Leaf Cone Push of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ConeExcision/ExcisionOfCokernel.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ConeExcision/ExcisionOfCokernel.lean#L22-L30

import Definitions.hex_ee.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfConePush
import Definitions.hex_e4.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfCokernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcPf

theorem LateralTheory.E.LeafExcPf.LeafConePush_of (hCok : LeafCokIso) : LeafConePush := by sorry
