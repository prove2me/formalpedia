-- Prove2me | Theorems.hex_b8.hex_b0.Thm_GlobalTheory_FieldPair_GraphPlace_trdeg_of_lift
-- name    : GlobalTheory.FieldPair.GraphPlace.trdeg_of_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:31:25.67379+00:00
-- url     : https://prove2.me/theorems/b8b01278-66c4-55c9-a923-ead2fc5286d6
-- title:
--   Graph Place: trdeg of lift
-- statement:
--   The Graph Place construction uses the trdeg of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTrBasis.lean#L39-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTrBasis.lean#L39-L89

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_e8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightedMonomialValuationOfParametersStatement
import Definitions.hex_e6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingGraphGenericPointOfInjectiveStatement
import Definitions.hex_93.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTrBasis
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.GraphPlace
variable {K L F W : Type} [Field K] [Field L] [Field F] [Field W] [Algebra K L] [Algebra K F] [Algebra L W]
  [Algebra K W] [IsScalarTower K L W]

theorem GlobalTheory.FieldPair.GraphPlace.trdeg_of_lift (ψ : L ⊗[K] F →ₐ[L] W) (hψ : Function.Injective ψ) (M : IntermediateField L W)
    (h1 : ∀ f, ψ (1 ⊗ₜ f) ∈ M) (h2 : M ≤ IntermediateField.adjoin L (Set.range fun f => ψ (1 ⊗ₜ f))) :
    Algebra.trdeg L M = Algebra.trdeg K F := by sorry
