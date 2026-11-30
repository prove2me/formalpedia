-- Prove2me | Theorems.hex_c3.hex_38.Thm_LateralTheory_E_LeafExcPf_excision_of_cokernel
-- name    : LateralTheory.E.LeafExcPf.excision_of_cokernel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:08:53.996146+00:00
-- url     : https://prove2.me/theorems/c338a8e4-cca4-51b8-a768-93fc8cd25f20
-- title:
--   Leaf Exc Pf: excision of cokernel
-- statement:
--   The Leaf Exc Pf construction uses the excision of cokernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ConeExcision/ExcisionOfCokernel.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ConeExcision/ExcisionOfCokernel.lean#L32-L34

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

theorem LateralTheory.E.LeafExcPf.excision_of_cokernel (hRel : LateralTheory.E.t_E6Cut.LeafRel) (hSq : LeafSq) (hCok : LeafCokIso) :
    LateralTheory.E.t_E6Cut.LeafExc := by sorry
