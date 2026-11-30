-- Prove2me | Theorems.hex_b3.hex_77.Thm_OAI_CubicEisenstein_diagonal_once_branch_fourier
-- name    : OAI.CubicEisenstein.diagonal_once_branch_fourier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T06:11:32.411531+00:00
-- url     : https://prove2.me/theorems/b37753a3-d8c0-46d5-8383-976d0f8a1d8c
-- title:
--   Cubic Eisenstein: diagonal once branch fourier
-- statement:
--   The Cubic Eisenstein construction uses the diagonal once branch fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Eisenstein/AffineCuspFourier.lean#L369-L388
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Eisenstein/AffineCuspFourier.lean#L369-L388

import Definitions.hex_8c.hex_e3.Def_OAI_NumberTheory_DirichletL_Reciprocity_RamifiedCuspPhases
import Definitions.hex_87.hex_72.Def_OAI_NumberTheory_DirichletL_Eisenstein_AffineCuspFourier
set_option autoImplicit false
open OAI
noncomputable section
open OAI.CubicEisenstein
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter
open MulChar AddChar
open MulChar AddChar
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics Ideal NumberField
open Filter
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open scoped BigOperators
open scoped BigOperators Classical
open scoped BigOperators Classical
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open scoped BigOperators Classical
open MeasureTheory Filter
open scoped BigOperators Classical MatrixGroups
open ActualEisensteinCubic ConcreteTraceCRT CubicJacobiGlobal CubicRamified
local notation "Eis" => ActualEisensteinCubic.O

theorem OAI.CubicEisenstein.diagonal_once_branch_fourier (u t:Eisˣ) (l:Fin 3) (j:ℕ) (h h1:Eis)
    (hr:(↑u⁻¹:Eis)^2*(onceCuspScale t*omega^l.val)=omega^j*ramifiedTraceLambda ∨
      (↑u⁻¹:Eis)^2*(onceCuspScale t*omega^l.val)=-(omega^j*ramifiedTraceLambda))
    (hh:h=(onceCuspScale t*omega^l.val)*h1) (hfreq:(3:Eis)∣h1+ramifiedAffineParameter j 1)
    (v:ℝ) (hv:0<v) (s:ℂ) (hs:2<s.re) :
    (∑'p:UnitLowerData,∫z in periodDomain,
      affineLowerTerm (onceCuspScale t*omega^l.val)
        ((↑u⁻¹:Eis)^2*(onceCuspScale t*omega^l.val)) z v s p.1.val p.2.val.val*
          ShortDraftTrace.breveE (-ninthCuspFrequency h*z))=
      (3:ℂ)*(3:ℂ)^(-s)*((v:ℂ)^(2-s)*sourceFourierKernel s (ninthCuspFrequency h*v))*
        ShortDraftTrace.breveE (ninthCuspFrequency h/eisEmbedding (onceCuspScale t*omega^l.val))*
          unramifiedCubicGaussSeries s
            (3*((↑u⁻¹:Eis)^2*(onceCuspScale t*omega^l.val))^2*h1) := by sorry
