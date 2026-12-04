-- Prove2me | Theorems.hex_ba.hex_ff.Thm_Formalism_L2_DIV_BlockDat_part_top
-- name    : Formalism.L2.DIV.BlockDat.part_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:46.277177+00:00
-- url     : https://prove2.me/theorems/baff6e71-b2c8-5299-bef5-238d63bf429e
-- title:
--   Block Dat: part top
-- statement:
--   The Block Dat construction uses the part top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RowLatLemmas.lean#L380-L435
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RowLatLemmas.lean#L380-L435

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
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
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G) (Z : Submodule K B.S.Forms)

theorem Formalism.L2.DIV.BlockDat.part_top {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (h : B.Ok s)
    (hX : ∀ χ ∈ ℓ.X, IsAbsIrrChar χ) (hZ : ∀ i, Z ≤ Z.comap (B.op i)) {ι : Type} [Fintype ι]
    (Sg : ι → Pl0 → K[X]) (hsep : ∀ i j, i ≠ j → ∃ P : B.Pl, Sg i (B.pl P) ≠ Sg j (B.pl P))
    (hsame : B.Z0 ℓ Z ≤ B.inV0 ℓ (Col.eigSum B.op fun x => ∃ i, B.HasRes (Sg i) x)) :
    (⨆ i, B.part ℓ Z (Sg i)) = ⊤ := by sorry
