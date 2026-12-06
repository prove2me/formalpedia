-- Prove2me | Theorems.hex_92.hex_93.Thm_GlobalTheory_T_exists_reduced_fibre_point
-- name    : GlobalTheory.T.exists_reduced_fibre_point
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:37:57.567269+00:00
-- url     : https://prove2.me/theorems/92932af9-9519-5b18-8adc-6b179272a07b
-- title:
--   T: exists reduced fibre point
-- statement:
--   The T construction uses the exists reduced fibre point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsReducedFibrePointStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsReducedFibrePointStatement.lean#L10-L12

import Mathlib
import Definitions.hex_80.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReducedFibrePoint
import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_a7.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReducedFibrePointStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_reduced_fibre_point : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ → ∀ (Z : Scheme.{0}) (f : Z ⟶ Spec (.of O)) (z : Z),
  z ∉ Z.basicOpen (f.appTop.hom ((Scheme.ΓSpecIso (.of O)).inv.hom ϖ)) → ∃ y : reducedSpecialFibre f, reducedSpecialι f y = z := by sorry
