-- Prove2me | Theorems.hex_8a.hex_16.Thm_GlobalTheory_VertUnitsNoeth_exists_model
-- name    : GlobalTheory.VertUnitsNoeth.exists_model
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:45:49.681269+00:00
-- url     : https://prove2.me/theorems/8a160ab3-02f8-5181-bb62-57725589e7a7
-- title:
--   Vert Units Noeth: exists model
-- statement:
--   The Vert Units Noeth construction uses the exists model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianModelOfDivisorOfConstants.lean#L37-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianModelOfDivisorOfConstants.lean#L37-L113

import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
import Definitions.hex_80.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianModelOfDivisorOfConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.VertUnitsNoeth
open GlobalTheory.NormalApprox TensorProduct

theorem GlobalTheory.VertUnitsNoeth.exists_model {T : Type} [CommRing T] [IsDomain T]
    (E : Type) [CommRing E] [Algebra (Polynomial T) E] [Algebra.Etale (Polynomial T) E]
    (ys : Finset E) (s : T) :
    ∃ S : Finset T, s ∈ loc S ∧ ∃ (EA : Type) (_ : CommRing EA) (_ : Algebra (Polynomial (loc S)) EA)
      (_ : Algebra.Etale (Polynomial (loc S)) EA) (e : EA →+* E),
      e.comp (algebraMap (Polynomial (loc S)) EA) =
        (algebraMap (Polynomial T) E).comp (Polynomial.mapRingHom (loc S).subtype) ∧
      Function.Injective e ∧ ∀ y ∈ ys, y ∈ e.range := by sorry
