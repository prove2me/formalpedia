-- Prove2me | Theorems.hex_5f.hex_7f.Thm_Formalism_IndefR_Cx_OrthogonalPartDecomposition_res_eq
-- name    : Formalism.IndefR.Cx.OrthogonalPartDecomposition.res_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:18:46.881269+00:00
-- url     : https://prove2.me/theorems/5f7f793e-38a6-5bbc-9e3b-f941c1e25264
-- title:
--   Orthogonal Part Decomposition: res eq
-- statement:
--   The Orthogonal Part Decomposition construction uses the res eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutPO.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutPO.lean#L18-L24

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

theorem Formalism.IndefR.Cx.OrthogonalPartDecomposition.res_eq {Xg : Finset (G → K)} {Sg Sg' : Pl0 → K[X]} (h : Sg ∈ B.resSet Xg) (h' : Sg' ∈ B.resSet Xg)
    {x : B.Pl × ℕ → K} (hx : B.HasRes Sg x) (hx' : B.HasRes Sg' x) : Sg = Sg' := by sorry
