-- Prove2me | Theorems.hex_93.hex_76.Thm_UpperTheory_hypercohomology_post_cl_eq_cl_comp
-- name    : UpperTheory.hypercohomology_post_cl_eq_cl_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:44:07.591543+00:00
-- url     : https://prove2.me/theorems/93766cf4-e3d4-5fab-9bb1-1e559053a428
-- title:
--   Upper Theory: hypercohomology post cl eq cl comp
-- statement:
--   The Upper Theory construction uses the hypercohomology post cl eq cl comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/HypercohomologyPostClEqClComp.lean#L6-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/HypercohomologyPostClEqClComp.lean#L6-L18

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_b4.hex_ff.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HypercohomologyPostClEqClComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc
set_option backward.isDefEq.respectTransparency false

theorem UpperTheory.hypercohomology_post_cl_eq_cl_comp :
    ∀ {M F G : Shv ℤ} (f : M ⟶ F) (g : F ⟶ G), HK.post ℤ (sgl M) g 0 (cl f) = cl (f ≫ g) := by sorry
