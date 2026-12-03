-- Prove2me | Theorems.hex_c8.hex_78.Thm_LateralTheory_EtaleTrace_Cov_eval_linear_form_div_mem_local_ring_of_coordinates_div_mem
-- name    : LateralTheory.EtaleTrace.Cov.eval_linear_form_div_mem_local_ring_of_coordinates_div_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:27.71793+00:00
-- url     : https://prove2.me/theorems/c878f43e-04d0-5f99-bdd6-fdfc21f127fd
-- title:
--   Cov: eval linear form div mem local ring of coordinates div mem
-- statement:
--   The Cov construction uses the eval linear form div mem local ring of coordinates div mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPfAll.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPfAll.lean#L26-L30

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

theorem LateralTheory.EtaleTrace.Cov.eval_linear_form_div_mem_local_ring_of_coordinates_div_mem {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ S k) (x : X) {n : ℕ}
    (u : Fin n → X.functionField) (t : X.functionField) (hu : ∀ j, u j / t ∈ loc X x)
    (g : MvPolynomial (Fin n) k) (hg : g.IsHomogeneous 1) : eval₂ (kHom p) u g / t ∈ loc X x := by sorry
