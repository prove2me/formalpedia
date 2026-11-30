-- Prove2me | Theorems.hex_b4.hex_ff.Thm_LateralTheory_E_FMrangePf_closure_sub_RR
-- name    : LateralTheory.E.FMrangePf.closure_sub_RR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:28:46.873183+00:00
-- url     : https://prove2.me/theorems/b4ff9a22-183e-5ca9-8bdc-0d92f161a5a0
-- title:
--   FMrange Pf: closure sub RR
-- statement:
--   The FMrange Pf construction uses the closure sub RR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FMrangePf.lean#L42-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FMrangePf.lean#L42-L56

import Definitions.hex_b2.hex_7f.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfSys
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_d3.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_FMrangePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.BuildCut LateralTheory.E.SysFMPf Topology
open LateralTheory LateralTheory.E LateralTheory.E.FMrangePf

theorem LateralTheory.E.FMrangePf.closure_sub_RR {P : Scheme.{0}} [CompactSpace P] [QuasiSeparatedSpace P] {W : Type} [CommRing W]
    (w : Spec (CommRingCat.of W) ⟶ P) (q : PrimeSpectrum W) :
    closure (w.toNormalization.base '' {p : Spec (CommRingCat.of W) | p.asIdeal ≤ q.asIdeal}) ⊆ RR w q := by sorry
