-- Prove2me | Theorems.hex_58.hex_7f.Thm_LateralTheory_EtaleTrace_Cov_GenInPf_away_eq
-- name    : LateralTheory.EtaleTrace.Cov.GenInPf.away_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:27.728234+00:00
-- url     : https://prove2.me/theorems/587f0ca3-940c-5e63-adaa-eaa504d416e1
-- title:
--   Gen In Pf: away eq
-- statement:
--   The Gen In Pf construction uses the away eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOfAwayPf.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOfAwayPf.lean#L26-L29

import Definitions.hex_05.hex_2d.Def_Development_EtaleCohomology_EtaleTrace_GenInPf
import Definitions.hex_31.hex_79.Def_Development_EtaleCohomology_EtaleTrace_GenOfAwayPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov LateralTheory.EtaleTrace.Cov.GenInPf
variable {k : Type} [Field k] {N : ℕ}

theorem LateralTheory.EtaleTrace.Cov.GenInPf.away_eq {X : Scheme.{0}} [IsIntegral X] (ι : X ⟶ PN k N) {n : ℕ}
    (f : MvPolynomial (Fin (N + 1)) k) (hf : f ∈ A k N n) (h : genericPoint X ∈ ι ⁻¹ᵁ Proj.basicOpen (A k N) f)
    (m : ℕ) (g : MvPolynomial (Fin (N + 1)) k) (hg : g ∈ A k N (m • n)) :
    away ι f hf h m g hg = pg ι _ h (Proj.awayToSection _ f (Away.mk _ hf m g hg)) := by sorry
