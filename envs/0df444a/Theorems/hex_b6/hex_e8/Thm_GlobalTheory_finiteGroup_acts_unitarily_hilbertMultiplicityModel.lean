-- Prove2me | Theorems.hex_b6.hex_e8.Thm_GlobalTheory_finiteGroup_acts_unitarily_hilbertMultiplicityModel
-- name    : GlobalTheory.finiteGroup_acts_unitarily_hilbertMultiplicityModel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:15:00.557154+00:00
-- url     : https://prove2.me/theorems/b6e844c6-40ff-588d-aa03-3d2ca0a184ce
-- title:
--   Global Theory: finite Group acts unitarily hilbert Multiplicity Model
-- statement:
--   The Global Theory construction uses the finite Group acts unitarily hilbert Multiplicity Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteGroupActsUnitarilyHilbertMultiplicityModel.lean#L18-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteGroupActsUnitarilyHilbertMultiplicityModel.lean#L18-L69

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_1a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLevChiFlagLEqOne
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_49.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarMapMulRightOfMemCompactSubgroup
import Definitions.hex_f9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicityInnerProductUnitTwistedRightTranslatStatement
import Definitions.hex_f5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLiftsStatement
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActsUnitarilyHilbertMultiplicityModel
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory

theorem GlobalTheory.finiteGroup_acts_unitarily_hilbertMultiplicityModel : ∀ {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (θ : InfFam D) (M : DSModel V S), ∀ (β : GL (Fin V.rank) (Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank) J χ, ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : H →ₗ[ℂ] MMap M) (d : ℂ) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)), (∀ x y, inner ℂ x y = d * ipM M μ 𝓕 (e x) (e y)) → Function.Injective e → (∀ x, e x ∈ Mult θ M J χ) → μ.IsHaarMeasure → IsFundamentalDomain (GQ V) 𝓕 μ → ∀ (g0 : G0 L.Pg L.r) (u : H ≃ₗ[ℂ] H), (∀ x v, e (u x) v = actG0 V β L g0 (e x v)) → ∀ x, ‖u x‖ = ‖x‖ := by sorry
