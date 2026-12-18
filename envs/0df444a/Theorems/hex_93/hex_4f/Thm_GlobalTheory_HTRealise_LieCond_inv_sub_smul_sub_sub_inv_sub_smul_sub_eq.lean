-- Prove2me | Theorems.hex_93.hex_4f.Thm_GlobalTheory_HTRealise_LieCond_inv_sub_smul_sub_sub_inv_sub_smul_sub_eq
-- name    : GlobalTheory.HTRealise.LieCond.inv_sub_smul_sub_sub_inv_sub_smul_sub_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:02:23.398772+00:00
-- url     : https://prove2.me/theorems/934f643f-3a46-583d-8802-3ee29dc626e4
-- title:
--   Lie Cond: inv sub smul sub sub inv sub smul sub eq
-- statement:
--   The Lie Cond construction uses the inv sub smul sub sub inv sub smul sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberGraphFiltrationLieOfMapIntoHodge.lean#L174-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberGraphFiltrationLieOfMapIntoHodge.lean#L174-L176

import Mathlib
import Definitions.hex_89.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoords
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Definitions.hex_6b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberGraphFiltrationLieOfMapIntoHodge
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
noncomputable section
open GlobalTheory GlobalTheory.HTRealise GlobalTheory.HTRealise.LieCond

theorem GlobalTheory.HTRealise.LieCond.inv_sub_smul_sub_sub_inv_sub_smul_sub_eq {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (X z : V) (r r' : k)
    (h : r - r' ≠ 0) : (r - r')⁻¹ • (X - r' • z) - (r - r')⁻¹ • (X - r • z) = z := by sorry
