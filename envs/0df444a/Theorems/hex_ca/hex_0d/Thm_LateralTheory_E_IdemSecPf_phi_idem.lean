-- Prove2me | Theorems.hex_ca.hex_0d.Thm_LateralTheory_E_IdemSecPf_phi_idem
-- name    : LateralTheory.E.IdemSecPf.phi_idem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:26:15.690822+00:00
-- url     : https://prove2.me/theorems/ca0dea99-a14c-5027-b1dd-370c8e4490f2
-- title:
--   Idem Sec Pf: phi idem
-- statement:
--   The Idem Sec Pf construction uses the phi idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemSecPf.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemSecPf.lean#L17-L32

import Definitions.hex_b2.hex_7f.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfSys
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_ad.hex_15.Def_Development_EtaleCohomology_EtaleSheaves_IdemSecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.SysFMPf
open LateralTheory LateralTheory.E LateralTheory.E.IdemSecPf

theorem LateralTheory.E.IdemSecPf.phi_idem {P : Scheme.{0}} [CompactSpace P] [QuasiSeparatedSpace P] {W : Type} [CommRing W]
    (w : Spec (CommRingCat.of W) ⟶ P) (e : W) (he : IsIdempotentElem e) : ∃ s, phi w s = e := by sorry
