-- Prove2me | Theorems.hex_cb.hex_fa.Thm_LateralTheory_E_LocTensorPf_resInt
-- name    : LateralTheory.E.LocTensorPf.resInt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:42:10.427171+00:00
-- url     : https://prove2.me/theorems/cbfa2047-9946-5831-ab84-13333dd1a25a
-- title:
--   Loc Tensor Pf: res Int
-- statement:
--   The Loc Tensor Pf construction uses the res Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocTensorPf.lean#L87-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocTensorPf.lean#L87-L95

import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
import Definitions.hex_24.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_LocTensorPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LocTensorPf
open IsLocalRing

theorem LateralTheory.E.LocTensorPf.resInt {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (b : A →+* B)
    (hb : b.IsIntegral) [IsLocalHom b] : (ResidueField.map b).IsIntegral := by sorry
