-- Prove2me | Theorems.hex_92.hex_7d.Thm_GlobalTheory_PullComp_isNormPull_comp
-- name    : GlobalTheory.PullComp.isNormPull_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:59:59.611683+00:00
-- url     : https://prove2.me/theorems/927da5bc-deea-5f28-81b4-81dbad876f4f
-- title:
--   Pull Comp: is Norm Pull comp
-- statement:
--   The Pull Comp construction uses the is Norm Pull comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IsNormalisedPullbackSectionMul.lean#L21-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IsNormalisedPullbackSectionMul.lean#L21-L57

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_a6.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalOfIsTwistPull
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PullMulValue
import Definitions.hex_3e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsNormalisedPullbackSectionMul
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PullComp
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] (L : RigLB A)

theorem GlobalTheory.PullComp.isNormPull_comp (φ ψ : A ⟶ A) [IsMonHom ψ] (a b c : ℤ) {T : Over S} {s : LB.Sec (LPow A L.L a T)}
    {s' : LB.Sec (LPow A L.L b T)} {s'' : LB.Sec (LPow A L.L c T)} (h : IsNormPull A L φ b a s s')
    (h' : IsNormPull A L ψ c b s' s'') : IsNormPull A L (ψ ≫ φ) c a s s'' := by sorry
