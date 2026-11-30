-- Prove2me | Theorems.hex_8e.hex_1a.Thm_LateralTheory_EtaleTrace_LSmoothPf_spec_C_smooth
-- name    : LateralTheory.EtaleTrace.LSmoothPf.spec_C_smooth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:41:19.940493+00:00
-- url     : https://prove2.me/theorems/8e1a7e1a-b729-557e-b6e2-f4918a8a9d9e
-- title:
--   LSmooth Pf: spec C smooth
-- statement:
--   The LSmooth Pf construction uses the spec C smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LSmoothPf.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LSmoothPf.lean#L31-L36

import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Definitions.hex_26.hex_c5.Def_Development_EtaleCohomology_EtaleTrace_LSmoothPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LSmoothPf
open CategoryTheory AlgebraicGeometry LateralTheory.EtaleTrace.LPdCut
attribute [local instance] MvPolynomial.gradedAlgebra

theorem LateralTheory.EtaleTrace.LSmoothPf.spec_C_smooth (k : Type) [Field k] (N : ℕ) :
    SmoothOfRelativeDimension N (Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin N) k))) := by sorry
