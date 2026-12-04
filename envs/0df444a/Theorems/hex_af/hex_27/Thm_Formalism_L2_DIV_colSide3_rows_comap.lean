-- Prove2me | Theorems.hex_af.hex_27.Thm_Formalism_L2_DIV_colSide3_rows_comap
-- name    : Formalism.L2.DIV.colSide3_rows_comap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:18:28.555194+00:00
-- url     : https://prove2.me/theorems/af272a5b-372a-5dc9-af1d-bd761f97c92f
-- title:
--   DIV: col Side3 rows comap
-- statement:
--   The DIV construction uses the col Side3 rows comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ColumnFamilyPlaceCharacterComap.lean#L296-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ColumnFamilyPlaceCharacterComap.lean#L296-L311

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {X : Col.Fields} {Pr : Col.Primes X} {R : Ranks} (W : Col.Wts X Pr.Word R) (Ch : Col.Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (hX : X.Ok)
variable (v0 : InfinitePlace X.K) {TU TC : Finset (Tup X.F X.E X.K S)} (h : TU ⊆ TC)
  (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
  (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
  (trIv : Fin R.m → (Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K) → Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K)
variable (Zs : DefSub (colFam3 W Ch sel hX v0 TC Xg S0 xiVal trIv).amb3)

theorem Formalism.L2.DIV.colSide3_rows_comap (P : Col.LevFam X.E X.K R.r Pr.vGs) (t : TupF TU) :
    (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).nV t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).nV (TupF.incl h t) ∧
      (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).HV t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).HV (TupF.incl h t) ∧
      (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).Mt t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).Mt (TupF.incl h t) ∧
      (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).dQ t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).dQ (TupF.incl h t) ∧
      (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).Pq t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).Pq (TupF.incl h t) ∧
      (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).XQ t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).XQ (TupF.incl h t) ∧
      (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).Qp t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).Qp (TupF.incl h t) := by sorry
