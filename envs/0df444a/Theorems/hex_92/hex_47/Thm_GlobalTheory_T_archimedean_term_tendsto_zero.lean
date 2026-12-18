-- Prove2me | Theorems.hex_92.hex_47.Thm_GlobalTheory_T_archimedean_term_tendsto_zero
-- name    : GlobalTheory.T.archimedean_term_tendsto_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T07:04:24.285379+00:00
-- url     : https://prove2.me/theorems/924764ab-fd1e-534b-96c6-3eda29126b49
-- title:
--   T: archimedean term tendsto zero
-- statement:
--   The T construction uses the archimedean term tendsto zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTermTendstoZeroStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTermTendstoZeroStatement.lean#L13-L14

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTermTendstoZero
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_cd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTermTendstoZeroStatement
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

theorem GlobalTheory.T.archimedean_term_tendsto_zero : GlobalTheory.CovTop.HypothesesXH → Hypotheses2 → HypothesesH → RegularAlteration → OnObj fun _ O _ _ _ _ => ∀ c (M : DRBase O c) (I : M.Emb) (z : M.B) (e m : ℕ) (s : (lbPow M.lamB m).Sec), I.Good z (e + 1) → I.Cuts s z e → Tendsto (fun R => M.arch R m s z e) atTop (𝓝 0) := by sorry
