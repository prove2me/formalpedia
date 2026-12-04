-- Prove2me | Theorems.hex_d3.hex_5e.Thm_GlobalTheory_FlatDVRFibre_genericPoint_mem_and_exists_not_mem
-- name    : GlobalTheory.FlatDVRFibre.genericPoint_mem_and_exists_not_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:29:52.284793+00:00
-- url     : https://prove2.me/theorems/d35e0098-a8da-58ab-a2b4-17d8f6ccf29f
-- title:
--   Flat DVRFibre: generic Point mem and exists not mem
-- statement:
--   The Flat DVRFibre construction uses the generic Point mem and exists not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatSchemeSpecialFibreNonempty.lean#L15-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatSchemeSpecialFibreNonempty.lean#L15-L44

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_24.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSchemeSpecialFibreNonempty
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
open GlobalTheory GlobalTheory.FlatDVRFibre

theorem GlobalTheory.FlatDVRFibre.genericPoint_mem_and_exists_not_mem :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ) (Z : Scheme.{0}) [IsIntegral Z] (f : Z ⟶ Spec (.of O)), Flat f → Nonempty (specialFibre f) →
  genericPoint Z ∈ Z.basicOpen (f.appTop.hom ((Scheme.ΓSpecIso (.of O)).inv.hom ϖ)) ∧ ∃ z : Z, z ∉ Z.basicOpen (f.appTop.hom ((Scheme.ΓSpecIso (.of O)).inv.hom ϖ)) := by sorry
