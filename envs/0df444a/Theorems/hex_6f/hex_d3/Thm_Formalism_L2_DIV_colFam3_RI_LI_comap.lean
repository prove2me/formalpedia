-- Prove2me | Theorems.hex_6f.hex_d3.Thm_Formalism_L2_DIV_colFam3_RI_LI_comap
-- name    : Formalism.L2.DIV.colFam3_RI_LI_comap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:18:26.166488+00:00
-- url     : https://prove2.me/theorems/6fd37138-2b22-5f32-bf54-9c0b6bcfc149
-- title:
--   DIV: col Fam3 RI LI comap
-- statement:
--   The DIV construction uses the col Fam3 RI LI comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ColumnFamilyPlaceCharacterComap.lean#L213-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ColumnFamilyPlaceCharacterComap.lean#L213-L217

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

theorem Formalism.L2.DIV.colFam3_RI_LI_comap (t : TupF TU) :
    (colFam3 W Ch sel hX v0 TU Xg S0 xiVal trIv).RI t = (colFam3 W Ch sel hX v0 TC Xg S0 xiVal trIv).RI (TupF.incl h t) ∧
      ∀ j, (colFam3 W Ch sel hX v0 TU Xg S0 xiVal trIv).LI j t =
        (colFam3 W Ch sel hX v0 TC Xg S0 xiVal trIv).LI j (TupF.incl h t) := by sorry
