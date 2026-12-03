-- Prove2me | Theorems.hex_9d.hex_b8.Thm_LateralTheory_EtaleTrace_Cov_PN_cover__9db866
-- name    : LateralTheory.EtaleTrace.Cov.PN_cover
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:28.009967+00:00
-- url     : https://prove2.me/theorems/9db86628-3d2b-5280-aa7f-776a563edfc8
-- title:
--   Cov: PN cover
-- statement:
--   The Cov construction uses the PN cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPfAll.lean#L39-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPfAll.lean#L39-L57

import Definitions.hex_93.hex_72.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfDense
import Definitions.hex_04.hex_62.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfAll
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

theorem LateralTheory.EtaleTrace.Cov.PN_cover (k : Type) [Field k] (d : ℕ) (y : PN k d) :
    ∃ i : Fin (d + 1), y ∈ Proj.basicOpen (homogeneousSubmodule (Fin (d + 1)) k) (X i) := by sorry
