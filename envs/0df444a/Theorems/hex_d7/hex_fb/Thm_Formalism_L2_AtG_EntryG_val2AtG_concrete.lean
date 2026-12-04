-- Prove2me | Theorems.hex_d7.hex_fb.Thm_Formalism_L2_AtG_EntryG_val2AtG_concrete
-- name    : Formalism.L2.AtG.EntryG.val2AtG_concrete
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:15:29.57906+00:00
-- url     : https://prove2.me/theorems/d7fbf636-1667-553a-8553-70fd617ec91a
-- title:
--   Entry G: val2 At G concrete
-- statement:
--   The Entry G construction uses the val2 At G concrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ExponentGrids/EntryG.lean#L203-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ExponentGrids/EntryG.lean#L203-L234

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
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Indef
variable {X : Fields} {Pr : Primes X} {Rk : Ranks} {W : Wts X Pr.Word Rk} {Ch : Chars X Pr Rk.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {Sg : Set ℕ}

theorem Formalism.L2.AtG.EntryG.val2AtG_concrete (hJ : JetAtSplit) (hX : X.Ok) {Bs : DefBase X.K} {Df0 Df1 : DefSide Bs} {P : LevFam X.E X.K Rk.r Pr.vGs}
    (Xg : Finset (G0 X.E Pr.vGs Rk.r → X.K)) {m2 : ℕ} {Gc : ChGlob X Rk.m} (mu : Bs.Tup → Tup X.F X.E X.K Sg)
    (cst : ∀ t, LocCst X (rowSG Pr sel (mu t))) (L : ∀ t, ChIdx X Pr Rk (QE sel (mu t : Chr X.F X.E X.K)))
    (hL : ∀ t, (L t).Ok Ch sel (mu t) (cst t) Gc m2) (hP : ∀ t, (mtildeGSD W Ch sel (mu t) P).Ok) (Mem : Type) (wd : Mem → Pr.Word)
    (b : ∀ t, Mem → (L t).β (m2 + 1)) (hY : ∀ t x, YbHyp (R := Rk) sel (mu t) (cst t) (L t) (wd x) m2 (b t x))
    (Am : Amb X) (hK : ∀ t x, Formalism.L2.Ker.KerEquivC W Ch sel (mu t) (cst t) (L t) Am (wd x) m2 (b t x) (hY t x) P)
    (hF : ∀ t x j, (chF W sel (mu t) (L t) (wd x) j).Ok) (ev : ∀ t, (Fin (Df1.nV t) → X.K) →ₗ[X.K] V0X W Ch sel (mu t) Xg P)
    (Sp : SPer (colFace hX Df1 Xg mu cst L hL hP Mem wd b hY (kerRec mu cst L wd b hY Am hK) hF ev)) (Nn : IndefNum Bs)
    (Pk : IndefCore Df0 Df1 (colFace hX Df1 Xg mu cst L hL hP Mem wd b hY (kerRec mu cst L wd b hY Am hK) hF ev) Sp Nn)
    (u : Mem) (Nu : Submodule (𝓞 X.K) (Fin (ramDim W Ch hX (wd u)) → X.K))
    (N : Formalism.L2.DIV.NumDatum) (Lv : Formalism.L2.GlobalTheoryTheory.Arith.Lev N) (sd : X.K) (Dx : ℕ → ℕ) (cg : Fin 2 → X.K) (Cc : ℝ)
    (hcg : ∀ i, ∃ n : ℕ, 0 < n ∧ cg i ^ n = 1)
    (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < Am.d) (lam : ℂ) (hlam : lam ≠ 0)
    (ϖ : Fin 2 → ℂ) (pE : Fin 2 → 𝓞 X.E) (hg : ∀ i, (N.g i).Prime) (hg2 : ∀ i, N.g i ≠ 2) (hgd : ∀ i, ¬ N.g i ∣ Am.d)
    (hϖ : ∀ i, IsQInt Am.d (ϖ i)) (hϖϖ : ∀ i, ϖ i * conj (ϖ i) = (N.g i : ℂ))
    (hpb : ∀ i, Am.σ₀ (Formalism.L2.GlobalTheoryTheory.Arith.eltBar sd (Lv.piG i)) = conj (ϖ i))
    (Dg : Bs.J → ℕ) (ab : Bs.J → ℕ × ℕ) (e : Fin 2 → Bs.J → ℝ)
    (hD : ∑ j, (Dg j : ℝ) = ∑ l ∈ N.lifts, (Dx l : ℝ))
    (hR : ∀ i, ∑ j, (((Fintype.card X.Tau * (ab j).2 * (ab j).1 : ℕ) : ℝ) - e i j) ≤
      Cc * (N.R.f : ℝ) * (N.R.m : ℝ) * (N.Nm : ℝ) * ((N.Nm : ℝ) + (N.R.t : ℝ)))
    (hE : ∀ (i : Fin 2) [Fact (N.g i).Prime] (w : HeightOneSpectrum (𝓞 X.K)), PlOver (N.g i) w →
      EntryGRec (W := W) (Ch := Ch) hX Df1 Xg mu cst L hL hP Mem wd b hY Am hK hF ev a₀ b₀ c₀ ha hd lam hlam (ϖ i) (pE i) u
        (Pk.cols.μ w) Nu w (N.g i) Dg ab (e i)) :
    ∀ i w, PlOver (N.g i) w →
      PerBd (colFace hX Df1 Xg mu cst L hL hP Mem wd b hY (kerRec mu cst L wd b hY Am hK) hF ev) u Nu (Pk.cols.μ w) w
        (colRhs N.lifts (N.g i) (fun j => Formalism.L2.GlobalTheoryTheory.Arith.eltBar sd (Lv.piG i) ^ Dx j) (cg i)
          (Cc * (N.R.f : ℝ) * (N.R.m : ℝ) * (N.Nm : ℝ) * ((N.Nm : ℝ) + (N.R.t : ℝ))) w) := by sorry
