-- Prove2me | Theorems.hex_52.hex_fa.Thm_LateralTheory_EtaleTrace_Cov_gU_eq
-- name    : LateralTheory.EtaleTrace.Cov.gU_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:48.998744+00:00
-- url     : https://prove2.me/theorems/52fabc61-6faf-56ae-86e7-987acc27d7a2
-- title:
--   Cov: g U eq
-- statement:
--   The Cov construction uses the g U eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOnAgreePf.lean#L83-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOnAgreePf.lean#L83-L90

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

theorem LateralTheory.EtaleTrace.Cov.gU_eq {X : Scheme.{0}} (U : X.Opens) (Y : Scheme.{0}) (πU : U.toScheme ⟶ Y) (x : X) (hx : x ∈ U) :
    U.fromSpecStalkOfMem x hx ≫ πU =
      Spec.map (πU.stalkMap ⟨x, hx⟩ ≫ inv (U.ι.stalkMap ⟨x, hx⟩)) ≫ Y.fromSpecStalk (πU ⟨x, hx⟩) := by sorry
