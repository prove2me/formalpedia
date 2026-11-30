-- Prove2me | Theorems.hex_c5.hex_34.Thm_LateralTheory_CohomologicalPurity_Bd_mono_free
-- name    : LateralTheory.CohomologicalPurity.Bd.mono_free
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:30:03.249797+00:00
-- url     : https://prove2.me/theorems/c53484ec-0458-571e-806e-14152b25a35c
-- title:
--   Bd: mono free
-- statement:
--   The Bd construction uses the mono free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafMonoPf.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafMonoPf.lean#L17-L20

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_7e.hex_9b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafMonoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd

theorem LateralTheory.CohomologicalPurity.Bd.mono_free (R : Type) [CommRing R] {P Q : PSh} (g : P ⟶ Q) [Mono g] : Mono ((free R).map g) := by sorry
