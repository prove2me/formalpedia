-- Prove2me | Theorems.hex_9e.hex_5e.Thm_GlobalTheory_lawsFieldsSeparately
-- name    : GlobalTheory.lawsFieldsSeparately
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:20:25.083436+00:00
-- url     : https://prove2.me/theorems/9e5edd82-3511-555a-9881-70fdda1363fb
-- title:
--   Global Theory: laws Fields Separately
-- statement:
--   The Global Theory construction uses the laws Fields Separately property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/LawsFieldsSeparately.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/LawsFieldsSeparately.lean#L11-L19

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory
open CategoryTheory AlgebraicGeometry

theorem GlobalTheory.lawsFieldsSeparately :
    _root_.ReciprocityTheory.ChartRestriction.G.Out.GlobalSectionsRankAlgClosed ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.SecBaseChangeSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.AmpleSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.KerPowSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.MulPullSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.MulNSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.CubeSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.SquareSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.RigiditySt ∧
      _root_.ReciprocityTheory.ChartRestriction.G.Out.WeilSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.WeilNondegSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.SymLiftSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.IrredSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.GoodPtSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.SerreSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.GlobalFnsSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.PolBaseChangeSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.QuotientSt ∧
      _root_.ReciprocityTheory.ChartRestriction.G.Out.SecBaseChangeAnySt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.SecTwistSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.CharPairSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.SmoothDenseSt := by sorry
