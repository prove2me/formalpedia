-- Prove2me | Theorems.hex_77.hex_e8.Thm_GlobalTheory_KerBaseChange_mem_span_of_sum_smul
-- name    : GlobalTheory.KerBaseChange.mem_span_of_sum_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:41:07.009509+00:00
-- url     : https://prove2.me/theorems/77e800a0-2dc3-5396-962e-d8ea05d981ab
-- title:
--   Ker Base Change: mem span of sum smul
-- statement:
--   The Ker Base Change construction uses the mem span of sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearRelationSectionsSpanEq.lean#L48-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearRelationSectionsSpanEq.lean#L48-L83

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_e5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RdIndepOfLawsM
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_1b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearRelationSectionsSpanEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.KerBaseChange

theorem GlobalTheory.KerBaseChange.mem_span_of_sum_smul {F V Y : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module ℂ Y]
    (σ : F →+* ℂ) (r : V →ₛₗ[σ] Y) (S : Submodule F V)
    (hI : ∀ (n : ℕ) (b : Fin n → V), (∀ i, b i ∈ S) → LinearIndependent F b →
      LinearIndependent ℂ (fun i => r (b i)))
    {κ ι : Type} [Fintype κ] [Fintype ι] (A : κ → ι → V) (hA : ∀ k i, A k i ∈ S)
    (z : κ → ℂ) (hz : ∀ i, ∑ k, z k • r (A k i) = 0) :
    z ∈ Submodule.span ℂ ((fun c : κ → F => fun k => σ (c k)) '' {c | ∀ i, ∑ k, c k • A k i = 0}) := by sorry
