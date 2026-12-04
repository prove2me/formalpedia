-- Prove2me | Theorems.hex_49.hex_3d.Thm_Formalism_L2_AtG_EntryG_term_bound
-- name    : Formalism.L2.AtG.EntryG.term_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:08:05.143014+00:00
-- url     : https://prove2.me/theorems/493d4a4f-d079-5651-b846-9140dfed123f
-- title:
--   Entry G: term bound
-- statement:
--   The Entry G construction uses the term bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ExponentGrids/EntryG.lean#L64-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ExponentGrids/EntryG.lean#L64-L92

import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_87.hex_36.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementKer
import Definitions.hex_50.hex_50.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ColumnBoundOfPaths
import Definitions.hex_ee.hex_d8.Def_Formalism_LocalToGlobal_ExponentGrids_IntegerShiftClosedExponent
import Definitions.hex_aa.hex_4e.Def_Formalism_LocalToGlobal_ExponentGrids_EntryG
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_96.hex_29.Thm_Formalism_LT_ExpP_term_bound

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
variable {X : Fields} {p : ℕ} [Fact p.Prime] {a b : ℕ}

theorem Formalism.L2.AtG.EntryG.term_bound (hJ : JetAtSplit) (A : Amb X) (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < A.d) (lam : ℂ) (hlam : lam ≠ 0)
    (ι : ℂ ≃+* ℂ_[p]) (ϖ : ℂ) (pE : 𝓞 X.E) (hp2 : p ≠ 2) (hpd : ¬ p ∣ A.d) (hϖ : IsQInt A.d ϖ) (hϖϖ : ϖ * conj ϖ = (p : ℂ))
    {D : ℕ} {e : ℝ} {T : Term X p a b} (hT : T.Ok A a₀ b₀ c₀ ha hd lam hlam ι ϖ pE D e) :
    ‖T.val A ι‖ * ‖ι (conj ϖ)‖ ^ D * ‖(p : ℂ_[p])‖ ^ (((Fintype.card X.Tau * b * a : ℕ) : ℝ) - e) ≤ 1 := by sorry
