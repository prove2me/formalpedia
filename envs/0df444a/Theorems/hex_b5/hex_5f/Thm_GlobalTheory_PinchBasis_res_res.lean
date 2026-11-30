-- Prove2me | Theorems.hex_b5.hex_5f.Thm_GlobalTheory_PinchBasis_res_res
-- name    : GlobalTheory.PinchBasis.res_res
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:18:10.813937+00:00
-- url     : https://prove2.me/theorems/b55fbce3-e56b-4fc3-89c2-0296a73ca78e
-- title:
--   Pinch Basis: res res
-- statement:
--   The Pinch Basis construction uses the res res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullbackAppOfIsBasisOpens.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullbackAppOfIsBasisOpens.lean#L37-L40

import Mathlib
import Definitions.hex_61.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackAppOfIsBasisOpens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PinchBasis

theorem GlobalTheory.PinchBasis.res_res (X : Scheme.{0}) {U V W : X.Opens} (i : V ⟶ U) (j : W ⟶ V) (k : W ⟶ U) (s : Γ(X, U)) :
    (X.presheaf.map j.op).hom ((X.presheaf.map i.op).hom s) = (X.presheaf.map k.op).hom s := by sorry
