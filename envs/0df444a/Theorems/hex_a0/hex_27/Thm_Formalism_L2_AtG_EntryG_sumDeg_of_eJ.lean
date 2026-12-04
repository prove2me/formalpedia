-- Prove2me | Theorems.hex_a0.hex_27.Thm_Formalism_L2_AtG_EntryG_sumDeg_of_eJ
-- name    : Formalism.L2.AtG.EntryG.sumDeg_of_eJ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:15:02.478602+00:00
-- url     : https://prove2.me/theorems/a027bdfd-33f4-5a49-9918-3ff29fa53fa4
-- title:
--   Entry G: sum Deg of e J
-- statement:
--   The Entry G construction uses the sum Deg of e J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ExponentGrids/EntryG.lean#L236-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ExponentGrids/EntryG.lean#L236-L238

import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_87.hex_36.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementKer
import Definitions.hex_50.hex_50.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ColumnBoundOfPaths
import Definitions.hex_ee.hex_d8.Def_Formalism_LocalToGlobal_ExponentGrids_IntegerShiftClosedExponent
import Definitions.hex_aa.hex_4e.Def_Formalism_LocalToGlobal_ExponentGrids_EntryG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.AtG Formalism.L2.AtG.EntryG
open Formalism.L2.Col (Fields Sp HomE homAt divLat IsSdLat)
open Formalism.L2.Ker (Amb DVar)
open Formalism.L2.AlgTh (KerStd SplitS JetAtSplit IsQInt GAt)
open Formalism.DivisionValues (vw PlOver)
open Formalism.L2.Indef (DefBase DefSide DefCols)
open Formalism.L2.DIV (PathData EmbAt IsExpansion ColsInt RowsInt LastInt UnitsInt StabDvd)
open Formalism.AtG (PerBd colRhs)
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Indef
variable {X : Fields} {Pr : Primes X} {Rk : Ranks} {W : Wts X Pr.Word Rk} {Ch : Chars X Pr Rk.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {Sg : Set ℕ}

theorem Formalism.L2.AtG.EntryG.sumDeg_of_eJ (N : Formalism.L2.DIV.NumDatum) (Dx : ℕ → ℕ) {J : Type} [Fintype J] (eJ : J ≃ Fin N.R.m) :
    ∑ j, ((Dx ((eJ j).1 + 1) : ℕ) : ℝ) = ∑ l ∈ N.lifts, (Dx l : ℝ) := by sorry
