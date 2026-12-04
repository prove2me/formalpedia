-- Prove2me | Theorems.hex_56.hex_b0.Thm_Formalism_IndefR_Cx_OrthogonalPartDecomposition_part_orth
-- name    : Formalism.IndefR.Cx.OrthogonalPartDecomposition.part_orth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:41:25.927073+00:00
-- url     : https://prove2.me/theorems/56b01981-2761-5190-9ce3-6a7bfb234781
-- title:
--   Orthogonal Part Decomposition: part orth
-- statement:
--   The Orthogonal Part Decomposition construction uses the part orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutPO.lean#L54-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutPO.lean#L54-L118

import Mathlib
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP
import Definitions.hex_ac.hex_2c.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutPO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting Formalism.IndefR.Cx.EigenprojectionMatrices
open Formalism.IndefR.Cx.OrthogonalPartDecomposition
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {v0 : InfinitePlace K} {s : ℕ} {Z : Submodule K B.S.Forms}

theorem Formalism.IndefR.Cx.OrthogonalPartDecomposition.part_orth (h : BlockHyp B ℓ v0 s) (hH : B.OkH) (hZ : ∀ i, Z ≤ Z.comap (B.op i)) (v : InfinitePlace K)
    {Sg Sg' : Pl0 → K[X]} (hSS : ∀ x, B.HasRes Sg' x → ¬ B.HasRes Sg x)
    {x y : Fin (B.dZ ℓ Z) → K} (hx : x ∈ B.part ℓ Z Sg) (hy : y ∈ B.part ℓ Z Sg') :
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (B.XQ ℓ Z) v x y = 0 := by sorry
