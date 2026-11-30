-- Prove2me | Theorems.hex_b6.hex_c6.Thm_LateralTheory_CohomologicalPurity_Cl_opnMap_id
-- name    : LateralTheory.CohomologicalPurity.Cl.opnMap_id
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:36:53.8214+00:00
-- url     : https://prove2.me/theorems/b6c601ae-d5a2-5346-9816-021126e8a5b7
-- title:
--   Cl: opn Map id
-- statement:
--   The Cl construction uses the opn Map id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDescPf.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDescPf.lean#L37-L42

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl

theorem LateralTheory.CohomologicalPurity.Cl.opnMap_id {X : Scheme.{0}} (U : X.Opens) (h) : opnMap (𝟙 X) U U h = 𝟙 _ := by sorry
