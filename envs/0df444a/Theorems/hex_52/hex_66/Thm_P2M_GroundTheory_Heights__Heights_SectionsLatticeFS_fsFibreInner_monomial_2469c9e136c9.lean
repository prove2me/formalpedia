-- Prove2me | Theorems.hex_52.hex_66.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fsFibreInner_monomial_2469c9e136c9
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fsFibreInner_monomial_2469c9e136c9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T02:33:53.492441+00:00
-- url     : https://prove2.me/theorems/5266355a-f83f-5d97-8442-8b3a44cfca40
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS fs Fibre Inner monomial 2469c9e136c9: P2 M Ground Theory Heights  Heights Sections Lattice FS fs Fibre Inner monomial 2469c9e136c9
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS fs Fibre Inner monomial 2469c9e136c9 construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS fs Fibre Inner monomial 2469c9e136c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/IntegralMonoInnerEqZero.lean#L196-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/IntegralMonoInnerEqZero.lean#L196-L227

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_a7.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_IntegralMonoInnerEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField GroundTheory.Arith.SchemeCoh
  MeasureTheory MvPolynomial TensorProduct
open scoped LinearAlgebra.Projectivization
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fsFibreInner_monomial_2469c9e136c9 (h : FSCoord.Statement.{0}) {K : Type} [Field K] [NumberField K]
    {N : ℕ} (σ : K →+* ℂ) (a b : Fin (N + 1) →₀ ℕ) (hb : b.degree = a.degree)
    (x : (self (𝓞 K) N).complexPoints (intEmb σ)) :
    fsFibreInner a.degree x
        ((self (𝓞 K) N).evalFibre (twistN (𝓞 K) N a.degree) σ x
          ((1 : ComplexAt σ) ⊗ₜ[𝓞 K] polySection (monomial_mem_grading (A := 𝓞 K) a rfl)))
        ((self (𝓞 K) N).evalFibre (twistN (𝓞 K) N a.degree) σ x
          ((1 : ComplexAt σ) ⊗ₜ[𝓞 K] polySection (monomial_mem_grading (A := 𝓞 K) b hb))) =
      L2MonomialOrthogonality.monoInner a.degree a b x.1.rep := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«fsFibreInner_monomial» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fsFibreInner_monomial_2469c9e136c9
