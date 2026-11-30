-- Prove2me | Theorems.hex_be.hex_ce.Thm_P2M_GlobalTheory_T_exists_hom_spec_of_le_ringOn__650f19768e36
-- name    : P2M_GlobalTheory_T_exists_hom_spec_of_le_ringOn__650f19768e36
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:08.907136+00:00
-- url     : https://prove2.me/theorems/bececbee-c8d8-5ee3-ae75-be84fcc9da25
-- title:
--   P2 M Global Theory T exists hom spec of le ring On  650f19768e36: P2 M Global Theory T exists hom spec of le ring On  650f19768e36
-- statement:
--   The P2 M Global Theory T exists hom spec of le ring On  650f19768e36 construction uses the P2 M Global Theory T exists hom spec of le ring On  650f19768e36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsHomSpecOfLeRingOnStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsHomSpecOfLeRingOnStatement.lean#L8-L9

import Mathlib
import Definitions.hex_be.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomSpecOfLeRingOn
import Definitions.hex_78.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsHomOpenPart
import Definitions.hex_4e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomSpecOfLeRingOnStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_hom_spec_of_le_ringOn__650f19768e36 : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω) (U₀ : M.Z.Opens) (R : Subalgebra o Ω), (U₀ : Set M.Z).Nonempty → R ≤ M.ringOn U₀ → ∃ u₀ : U₀.toScheme ⟶ Sp R, ∀ eta : Sp Ω ⟶ U₀.toScheme, eta ≫ U₀.ι = M.pt → eta ≫ u₀ = spMap R.val.toRingHom := by sorry

alias «GlobalTheory».«T».«exists_hom_spec_of_le_ringOn'» := P2M_GlobalTheory_T_exists_hom_spec_of_le_ringOn__650f19768e36
