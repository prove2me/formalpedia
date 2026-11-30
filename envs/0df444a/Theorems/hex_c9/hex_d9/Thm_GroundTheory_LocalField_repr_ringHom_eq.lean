-- Prove2me | Theorems.hex_c9.hex_d9.Thm_GroundTheory_LocalField_repr_ringHom_eq
-- name    : GroundTheory.LocalField.repr_ringHom_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:53:27.246128+00:00
-- url     : https://prove2.me/theorems/c9d96d64-489e-5992-a22a-dd4ebcdeae25
-- title:
--   Local Field: repr ring Hom eq
-- statement:
--   The Local Field construction uses the repr ring Hom eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/TwistedPoint.lean#L152-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/TwistedPoint.lean#L152-L166

import Mathlib
import Definitions.hex_b0.hex_6f.Def_GroundTheory_LocalFields_LubinTateReciprocity_RootEval
import Definitions.hex_01.hex_00.Def_GroundTheory_LocalFields_FormalGroups_OverUnramified
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Definitions.hex_ff.hex_35.Def_GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup
open GroundTheory GroundTheory.LocalField
variable {B : Type*} [CommRing B] {P : Polynomial B}

theorem GroundTheory.LocalField.repr_ringHom_eq (T : AdjoinRoot P →+* AdjoinRoot P) (ψ : B → B)
    (hof : ∀ b : B, T (AdjoinRoot.of P b) = AdjoinRoot.of P (ψ b))
    (hroot : T (AdjoinRoot.root P) = AdjoinRoot.root P) (pb : PowerBasis B (AdjoinRoot P))
    (hgen : pb.gen = AdjoinRoot.root P) (z : AdjoinRoot P) (i : Fin pb.dim) :
    pb.basis.repr (T z) i = ψ (pb.basis.repr z i) := by sorry
