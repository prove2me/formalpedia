-- Prove2me | Theorems.hex_ae.hex_28.Thm_LateralTheory_E_LeafOneExistsPf_CocycleOfSec_leafCocycleOfSec_pf
-- name    : LateralTheory.E.LeafOneExistsPf.CocycleOfSec.leafCocycleOfSec_pf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:44.407863+00:00
-- url     : https://prove2.me/theorems/ae283c5e-6437-5337-8ab9-a619cb55a42b
-- title:
--   Cocycle Of Sec: leaf Cocycle Of Sec pf
-- statement:
--   The Cocycle Of Sec construction uses the leaf Cocycle Of Sec pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnitExistence/CocycleOfSec.lean#L115-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnitExistence/CocycleOfSec.lean#L115-L116

import Definitions.hex_6f.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_UnitExistence
import Definitions.hex_c0.hex_ec.Def_Development_EtaleCohomology_EtaleSheaves_UnitExistence_CocycleOfSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafOneExistsPf LateralTheory.E.LeafOneExistsPf.CocycleOfSec

theorem LateralTheory.E.LeafOneExistsPf.CocycleOfSec.leafCocycleOfSec_pf : LeafCocycleOfSec := by sorry
