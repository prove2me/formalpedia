-- Prove2me | Theorems.hex_61.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArithmeticCovolumeFinite_of_remaining_52143e8347f3
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArithmeticCovolumeFinite_of_remaining_52143e8347f3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T14:35:44.058416+00:00
-- url     : https://prove2.me/theorems/61ec04ec-f7a1-5cc0-856b-75aea910ce5a
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Arithmetic Covolume Finite of remaining 52143e8347f3: P2 M Ground Theory Heights  Heights Finite Covolume Arithmetic Covolume Finite of remaining 52
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Arithmetic Covolume Finite of remaining 52143e8347f3 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Arithmetic Covolume Finite of remaining 52143e8347f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/MainOf.lean#L83-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/MainOf.lean#L83-L97

import Mathlib
import Definitions.hex_e5.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_OfUnfolding
import Definitions.hex_89.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArchUnimodular
import Definitions.hex_36.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PMajorantStabCompact
import Definitions.hex_6d.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLineStabHaar
import Definitions.hex_71.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PSemidirectCovering
import Definitions.hex_25.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PStabilizerLevi
import Definitions.hex_fb.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnipotentModulus
import Definitions.hex_2c.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnipotentCocompact
import Definitions.hex_d6.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PCongruenceLift
import Definitions.hex_58.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_MainOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix Topology MeasureTheory
open scoped Pointwise ComplexOrder ENNReal NumberField.AdeleRing
noncomputable section
universe u
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable
    (hTE : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), TorusEmbedding.Statement h v)
    (hLE : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), LineEigenvalue.Statement h v)
    (hTM : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), TorusModulus.Statement h v)
    (hSH : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), SemidirectHaar.Statement (archUnitary h v) (InfinitePlace E → ℂˣ))
    (hUI : UnitsInvHaar.Statement (InfinitePlace E))
    (hCP : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), UnipotentCoordProper.Statement h v)
    (hUH : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), UnipotentHorizontal.Statement h v)
    (hUZ : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), UnipotentCentral.Statement h v)
variable {W : Type u} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (h : HermitianForm F E W) (v : Basis ι E W)
variable (hTE' : TorusEmbedding.Statement h v) (hLE' : LineEigenvalue.Statement h v)
    (hTM' : TorusModulus.Statement h v)
    (hSH' : SemidirectHaar.Statement (archUnitary h v) (InfinitePlace E → ℂˣ))
    (hCP' : UnipotentCoordProper.Statement h v) (hUH' : UnipotentHorizontal.Statement h v)
    (hUZ' : UnipotentCentral.Statement h v)
include hTE hLE hTM hSH hUI hCP hUH hUZ hTE' hLE' hTM' hSH' hCP' hUH' hUZ'

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArithmeticCovolumeFinite_of_remaining_52143e8347f3 : ArithmeticCovolumeFinite.Statement h v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«ArithmeticCovolumeFinite».«of_remaining» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArithmeticCovolumeFinite_of_remaining_52143e8347f3
