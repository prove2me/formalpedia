-- Prove2me | Theorems.hex_93.hex_f9.Thm_Formalism_L2_Col_cols_nondegenerate
-- name    : Formalism.L2.Col.cols_nondegenerate
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:00:44.625343+00:00
-- url     : https://prove2.me/theorems/93f900f2-476b-580c-875a-99150249fc1c
-- title:
--   Col: cols nondegenerate
-- statement:
--   The Col construction uses the cols nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NonDeg.lean#L942-L965
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NonDeg.lean#L942-L965

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
open ComplexOrder

theorem Formalism.L2.Col.cols_nondegenerate : ∃ (X : Fields) (Pr : Primes X) (Ch : Chars X Pr Examples₂.R0.m) (Ps : CharT X Pr)
    (W : Wts X Pr.Word Examples₂.R0) (hX : X.Ok) (a : ℝ),
    Pr.Ok ∧ Ch.Ok ∧ Ps.Ok ∧ W.Ok ∧ Sizes Pr W a ∧ W.tops.Nonempty ∧ Nonempty Pr.Word ∧
      ∀ u : Pr.Word,
        (colGSD W Ch u 0).Free ∧ (colGSD W Ch u 0).FreeOnCl (DiaG X.E (Pr.vT u)) ∧
        0 < finrank X.K (MramV W Ch u) ∧ finrank X.K (MramV W Ch u) < finrank X.K (MfV W Ch u) ∧
        (∀ P, NmOp W Ch u 0 P ≠ 0 ∧ UOp W Ch u 0 P ≠ 0 ∧ DOp W Ch u 0 P ≠ 0) ∧
        (∃ w : HeightOneSpectrum (𝓞 X.K), seenC Pr u w ∧ (VVTc W u w).Nonempty) ∧
        Submodule.IsLattice X.K (MfL W Ch u) ∧ Submodule.IsLattice X.K (MramL W Ch u) ∧
        MfL W Ch u ≠ ⊥ ∧ MramL W Ch u ≠ ⊥ ∧ (Mu0H W Ch hX u).Good ∧ (MramH W Ch hX u).Good ∧
        (∀ j d, Submodule.IsLattice X.K ((colGSD W Ch u j).Del d) ∧ (colGSD W Ch u j).Del d ≠ ⊥) ∧
        ∀ (j : ℕ) (v : InfinitePlace X.K) (φ : ColV W Ch u j), φ ≠ 0 →
          0 < (colGSD W Ch u j).ipAt (colOk W Ch hX u j) v φ φ := by sorry
