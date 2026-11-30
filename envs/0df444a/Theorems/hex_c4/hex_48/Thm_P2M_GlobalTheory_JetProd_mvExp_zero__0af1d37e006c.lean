-- Prove2me | Theorems.hex_c4.hex_48.Thm_P2M_GlobalTheory_JetProd_mvExp_zero__0af1d37e006c
-- name    : P2M_GlobalTheory_JetProd_mvExp_zero__0af1d37e006c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:05:58.597908+00:00
-- url     : https://prove2.me/theorems/c448a089-3430-5f57-9fcf-835bde9a08d9
-- title:
--   P2 M Global Theory Jet Prod mv Exp zero  0af1d37e006c: P2 M Global Theory Jet Prod mv Exp zero  0af1d37e006c
-- statement:
--   The P2 M Global Theory Jet Prod mv Exp zero  0af1d37e006c construction uses the P2 M Global Theory Jet Prod mv Exp zero  0af1d37e006c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/JetAt0ProdRename.lean#L219-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/JetAt0ProdRename.lean#L219-L228

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_JetAt0ProdRename
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.JetProd
open Finsupp
variable {C : Type} [Field C] {ι τ : Type} [Fintype ι] {σ : ι → Type} (e : ∀ i, σ i ↪ τ)

theorem P2M_GlobalTheory_JetProd_mvExp_zero__0af1d37e006c {σ : Type} : mvExp (0 : MvPowerSeries σ C) = 1 := by sorry

alias «GlobalTheory».«JetProd».«mvExp_zero'» := P2M_GlobalTheory_JetProd_mvExp_zero__0af1d37e006c
