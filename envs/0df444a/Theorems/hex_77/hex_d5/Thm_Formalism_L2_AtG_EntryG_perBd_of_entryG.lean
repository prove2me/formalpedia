-- Prove2me | Theorems.hex_77.hex_d5.Thm_Formalism_L2_AtG_EntryG_perBd_of_entryG
-- name    : Formalism.L2.AtG.EntryG.perBd_of_entryG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:07:51.335344+00:00
-- url     : https://prove2.me/theorems/77d55423-892b-5570-8682-f5702dd26d00
-- title:
--   Entry G: per Bd of entry G
-- statement:
--   The Entry G construction uses the per Bd of entry G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ExponentGrids/EntryG.lean#L153-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ExponentGrids/EntryG.lean#L153-L179

import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_87.hex_36.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementKer
import Definitions.hex_50.hex_50.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ColumnBoundOfPaths
import Definitions.hex_ee.hex_d8.Def_Formalism_LocalToGlobal_ExponentGrids_IntegerShiftClosedExponent
import Definitions.hex_aa.hex_4e.Def_Formalism_LocalToGlobal_ExponentGrids_EntryG
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj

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
variable {X : Fields}

theorem Formalism.L2.AtG.EntryG.perBd_of_entryG (hJ : JetAtSplit) (A : Amb X) (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < A.d) (lam : ℂ) (hlam : lam ≠ 0)
    (ϖ : ℂ) (pE : 𝓞 X.E) {Bs : DefBase X.K} {Df : DefSide Bs} (Dc : DefCols Df) (u : Dc.Mem) (t : Bs.Tup)
    (Nu : Submodule (𝓞 X.K) (Fin (Dc.a u) → X.K)) (w : HeightOneSpectrum (𝓞 X.K)) (g : ℕ) [Fact g.Prime]
    (Dg : Bs.J → ℕ) (ab : Bs.J → ℕ × ℕ) (e : Bs.J → ℝ)
    (hg2 : g ≠ 2) (hgd : ¬ g ∣ A.d) (hϖ : IsQInt A.d ϖ) (hϖϖ : ϖ * conj ϖ = (g : ℂ)) (pb : X.K) (hpb : A.σ₀ pb = conj ϖ)
    (hw : PlOver g w) (h : EntryG A a₀ b₀ c₀ ha hd lam hlam ϖ pE Dc u t Nu w g Dg ab e)
    {Jx : Type} (sx : Finset Jx) (Dx : Jx → ℕ) (cg : X.K) (E0 : ℝ) (hcg : ∃ k : ℕ, 0 < k ∧ cg ^ k = 1)
    (hD : ∑ j, (Dg j : ℝ) = ∑ l ∈ sx, (Dx l : ℝ))
    (hR : ∑ j, (((Fintype.card X.Tau * (ab j).2 * (ab j).1 : ℕ) : ℝ) - e j) ≤ E0) :
    PerBd Dc u Nu t w (colRhs sx g (fun l => pb ^ Dx l) cg E0 w) := by sorry
