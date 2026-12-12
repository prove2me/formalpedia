-- Prove2me | Theorems.hex_7b.hex_1f.Thm_GlobalTheory_AscFin_OneOrbitAt_core_coord
-- name    : GlobalTheory.AscFin.OneOrbitAt.core_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:40:30.599952+00:00
-- url     : https://prove2.me/theorems/7b1f4a61-fe17-5d08-93a1-c2ad7bea73f2
-- title:
--   One Orbit At: core coord
-- statement:
--   The One Orbit At construction uses the core coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitPlaceTuplesOneOrbitModUniformizerPower.lean#L103-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitPlaceTuplesOneOrbitModUniformizerPower.lean#L103-L211

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_80.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralBasisCompletion
import Definitions.hex_d1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceMatrixEqOfAgreeWithFramedGL
import Definitions.hex_75.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSplitPlaceHermitianFrameGLEmbedding
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_22.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsMaximalCompactUnnComponentStandardCartanIn
import Definitions.hex_a1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFrameProperties
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceTuplesOneOrbitModUniformizerPower
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open ValuativeRel
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.OneOrbitAt

theorem GlobalTheory.AscFin.OneOrbitAt.core_coord {O k : Type} [CommRing O] [Field k] [Algebra O k] (hinj : Function.Injective (algebraMap O k))
    (I : Ideal O) (hI : I ≤ Ideal.jacobson ⊥) {N ρ : ℕ}
    (P PA : Matrix (Fin N) (Fin (ρ + 1)) k) (Q QA : Matrix (Fin (ρ + 1)) (Fin N) k)
    (U Uc : Matrix (Fin (ρ + 1)) (Fin (ρ + 1)) k)
    (hU : ∀ j, U (Fin.last ρ) j = if j = Fin.last ρ then 1 else 0)
    (hUc : ∀ j, Uc (Fin.last ρ) j = if j = Fin.last ρ then 1 else 0)
    (hG : (Q + QA) * (P + PA) = Ucᵀ * (Q * P) * U)
    (ι ι' : Fin (ρ + 1) → Fin N) (s t : Fin (ρ + 1) → k) (hι : Function.Injective ι) (hι' : Function.Injective ι')
    (hx : ∀ a b, ι' b = ι a → a = Fin.last ρ ∧ b = Fin.last ρ)
    (h1 : ∀ q i, s q * P i q = if i = ι q then 1 else 0)
    (h2 : ∀ q i, t q * Q q i = if i = ι' q then 1 else 0)
    (ha1 : ∀ q i, ∃ z ∈ I, algebraMap O k z = s q * PA i q)
    (ha2 : ∀ q i, ∃ z ∈ I, algebraMap O k z = t q * QA q i) :
    ∃ k₀ : GL (Fin N) O, (∀ i j, (k₀.1 - 1) i j ∈ I) ∧ k₀.1.map (algebraMap O k) * P = P + PA ∧
      (Q + QA) * k₀.1.map (algebraMap O k) = Q := by sorry
