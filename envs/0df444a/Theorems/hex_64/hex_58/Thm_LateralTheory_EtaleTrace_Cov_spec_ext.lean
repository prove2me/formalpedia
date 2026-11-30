-- Prove2me | Theorems.hex_64.hex_58.Thm_LateralTheory_EtaleTrace_Cov_spec_ext
-- name    : LateralTheory.EtaleTrace.Cov.spec_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:47.956322+00:00
-- url     : https://prove2.me/theorems/64585ca3-a159-5559-a84b-cb7d305401cc
-- title:
--   Cov: spec ext
-- statement:
--   The Cov construction uses the spec ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOnAgreePf.lean#L71-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOnAgreePf.lean#L71-L81

import Definitions.hex_9f.hex_bd.Def_Development_EtaleCohomology_EtaleTrace_GenOutGluePf
import Definitions.hex_93.hex_0c.Def_Development_EtaleCohomology_EtaleTrace_GenOnAgreePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
variable {k : Type} [Field k] {N : ℕ}

theorem LateralTheory.EtaleTrace.Cov.spec_ext {Y : Scheme.{0}} {R : CommRingCat.{0}} (y y' : Y) (hyy : y = y')
    (φ : Y.presheaf.stalk y ⟶ R) (φ' : Y.presheaf.stalk y' ⟶ R)
    (h : ∀ (W : Y.Opens) (hy : y ∈ W) (hy' : y' ∈ W) (s : Γ(Y, W)),
      φ.hom (Y.presheaf.germ W y hy s) = φ'.hom (Y.presheaf.germ W y' hy' s)) :
    Spec.map φ ≫ Y.fromSpecStalk y = Spec.map φ' ≫ Y.fromSpecStalk y' := by sorry
