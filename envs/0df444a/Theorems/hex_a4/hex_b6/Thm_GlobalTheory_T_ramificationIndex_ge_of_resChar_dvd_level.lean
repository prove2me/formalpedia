-- Prove2me | Theorems.hex_a4.hex_b6.Thm_GlobalTheory_T_ramificationIndex_ge_of_resChar_dvd_level
-- name    : GlobalTheory.T.ramificationIndex_ge_of_resChar_dvd_level
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:47:38.100468+00:00
-- url     : https://prove2.me/theorems/a4b6fdfc-9aa6-598b-8831-45cff36b9b54
-- title:
--   T: ramification Index ge of res Char dvd level
-- statement:
--   The T construction uses the ramification Index ge of res Char dvd level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RamificationIndexGeOfResCharDvdLevelStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RamificationIndexGeOfResCharDvdLevelStatement.lean#L10-L11

import Mathlib
import Definitions.hex_2d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RamificationIndexGeOfResCharDvdLevel
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_25.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RamificationIndexGeOfResCharDvdLevelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (AvFSt HTFSt UpFSt)
open GlobalTheory.RunDepth GlobalTheory.CharDepth
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ramificationIndex_ge_of_resChar_dvd_level : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (l : Level H) (c : Coeff l) (la : HeightOneSpectrum (𝓞 c.F)), resCharOf la ∣ l.M → resCharOf la - 1 ≤ ramOverZ la := by sorry
