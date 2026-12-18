-- Prove2me | Theorems.hex_ac.hex_1e.Thm_GlobalTheory_T_de_rham_base_good_embedding
-- name    : GlobalTheory.T.de_rham_base_good_embedding
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:01:35.541148+00:00
-- url     : https://prove2.me/theorems/ac1ef77c-848c-54f2-a1d2-71bb62e7e9a3
-- title:
--   T: de rham base good embedding
-- statement:
--   The T construction uses the de rham base good embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamBaseGoodEmbeddingStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamBaseGoodEmbeddingStatement.lean#L13-L14

import Mathlib
import Definitions.hex_80.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamBaseGoodEmbedding
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_54.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamBaseGoodEmbeddingStatement
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.de_rham_base_good_embedding : GlobalTheory.CovTop.HypothesesXH → Hypotheses2 → HypothesesH → RegularAlteration → OnObj fun D O _ _ _ _ => 1 ≤ dimGr D.what₂.Tau O.N O.j ∧ ∀ c (M : DRBase O c), ∃ I : M.Emb, I.Good (genericPoint M.B) (dimGr D.what₂.Tau O.N O.j - 1) := by sorry
