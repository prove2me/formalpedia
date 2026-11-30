-- Prove2me | Theorems.hex_ae.hex_7f.Thm_LateralTheory_EtaleTrace_Cov_kHom_mem_loc
-- name    : LateralTheory.EtaleTrace.Cov.kHom_mem_loc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:26:14.447053+00:00
-- url     : https://prove2.me/theorems/ae7f58b7-1465-55f2-9a9b-71bd31a32157
-- title:
--   Cov: k Hom mem loc
-- statement:
--   The Cov construction uses the k Hom mem loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LCoverCut.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LCoverCut.lean#L96-L99

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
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

theorem LateralTheory.EtaleTrace.Cov.kHom_mem_loc {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ S k) (x : X) (c : k) :
    kHom p c ∈ loc X x := by sorry
