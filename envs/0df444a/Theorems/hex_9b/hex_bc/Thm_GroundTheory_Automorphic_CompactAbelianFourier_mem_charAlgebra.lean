-- Prove2me | Theorems.hex_9b.hex_bc.Thm_GroundTheory_Automorphic_CompactAbelianFourier_mem_charAlgebra
-- name    : GroundTheory.Automorphic.CompactAbelianFourier.mem_charAlgebra
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:16:16.652131+00:00
-- url     : https://prove2.me/theorems/9bbcfd75-9aa6-5b1b-b595-d75066b4822b
-- title:
--   Compact Abelian Fourier: mem char Algebra
-- statement:
--   The Compact Abelian Fourier construction uses the mem char Algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactAbelianCharacters.lean#L477-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactAbelianCharacters.lean#L477-L478

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MeasureTheory Filter Topology Module End
open scoped InnerProductSpace ComplexConjugate ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.CompactAbelianFourier
noncomputable section
set_option linter.unusedSectionVars false
variable {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [T2Space C]

theorem GroundTheory.Automorphic.CompactAbelianFourier.mem_charAlgebra {f : C(C, ℂ)} :
    f ∈ charAlgebra (C := C) ↔ f ∈ Submodule.span ℂ (Set.range (charCM (C := C))) := by sorry
