-- Prove2me | Theorems.hex_79.hex_4f.Thm_LateralTheory_E_LeafCoordsPointResPf_nu_D
-- name    : LateralTheory.E.LeafCoordsPointResPf.nu_D
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:04:39.779795+00:00
-- url     : https://prove2.me/theorems/794fd860-0cd4-51a7-bda0-4997ea1f3193
-- title:
--   Leaf Coords Point Res Pf: nu D
-- statement:
--   The Leaf Coords Point Res Pf construction uses the nu D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfNu.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfNu.lean#L17-L19

import Definitions.hex_f6.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfDelta
import Definitions.hex_35.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfNu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointResPf
open LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPointPf
open scoped TensorProduct
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B) (P : Ideal B) [P.IsPrime]

theorem LateralTheory.E.LeafCoordsPointResPf.nu_D (x : B) : nu (A := A) I P ((1 : P.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B x) =
    (1 : P.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A (B ⧸ I) (Ideal.Quotient.mk I x) := by sorry
