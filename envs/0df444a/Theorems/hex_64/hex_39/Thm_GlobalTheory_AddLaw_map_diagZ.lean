-- Prove2me | Theorems.hex_64.hex_39.Thm_GlobalTheory_AddLaw_map_diagZ
-- name    : GlobalTheory.AddLaw.map_diagZ
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T11:44:49.766745+00:00
-- url     : https://prove2.me/theorems/643992b3-8c5c-4854-864f-efa48a172ee3
-- title:
--   Add Law: map diag Z
-- statement:
--   The Add Law construction uses the map diag Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/DiagZEqNegAddY.lean#L624-L627
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/DiagZEqNegAddY.lean#L624-L627

import Mathlib
import Definitions.hex_ff.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_DiagZEqNegAddY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WeierstrassCurve WeierstrassCurve.Projective
open GlobalTheory GlobalTheory.AddLaw
variable {R S : Type*} [CommRing R] [CommRing S]
variable {W : Projective R}

theorem GlobalTheory.AddLaw.map_diagZ (f : R →+* S) (P Q : Fin 3 → R) :
    diagZ (W.map f) (f ∘ P) (f ∘ Q) = f (diagZ W P Q) := by sorry
