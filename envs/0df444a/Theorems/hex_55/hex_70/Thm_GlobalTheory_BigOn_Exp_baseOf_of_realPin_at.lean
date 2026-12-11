-- Prove2me | Theorems.hex_55.hex_70.Thm_GlobalTheory_BigOn_Exp_baseOf_of_realPin_at
-- name    : GlobalTheory.BigOn.Exp.baseOf_of_realPin_at
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T21:08:58.293917+00:00
-- url     : https://prove2.me/theorems/5570b3b8-8844-5d33-b5c8-3179343ac9cb
-- title:
--   Exp: base Of of real Pin at
-- statement:
--   The Exp construction uses the base Of of real Pin at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSmallGeneration.lean#L46-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSmallGeneration.lean#L46-L64

import Mathlib
import Definitions.hex_ab.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvOfRoot
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_0d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoefScale
import Definitions.hex_40.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientMapUniqueBijectiveComplexExtension
import Definitions.hex_55.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodBaseDataWeightEqLiftCoeffModuleWeight
import Definitions.hex_ef.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLinkOfWeightRowsStatement
import Definitions.hex_c7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSmallGeneration
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie
open Formalism.L2.Theta GlobalTheory.ExportSeries GlobalTheory.ConjTwist
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Exp

theorem GlobalTheory.BigOn.Exp.baseOf_of_realPin_at {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 I0 T0 : Type}
    {A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T0 D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
    {Rl : RealDat3 D A3 Ks} {cG : G0 Rl.Pg D.R.r ≃* G0g D.nd}
    (hL : Rl.toLevCh.Is A3.A.μ0) {ρ : Setup D.ntw} (hρ : ρ.Good) (hp : RealPin Rl cG ρ) (i : D.ntw.Tw)
    (j : Fin D.R.m) (b : Bool) : BaseOf Rl.toRealDat j (ρ.B i j b) := by sorry
