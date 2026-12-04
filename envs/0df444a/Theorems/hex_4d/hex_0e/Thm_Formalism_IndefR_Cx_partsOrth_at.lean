-- Prove2me | Theorems.hex_4d.hex_0e.Thm_Formalism_IndefR_Cx_partsOrth_at
-- name    : Formalism.IndefR.Cx.partsOrth_at
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:41:34.628158+00:00
-- url     : https://prove2.me/theorems/4d0e504a-f0c1-57c7-a1a5-81c57913da8c
-- title:
--   Cx: parts Orth at
-- statement:
--   The Cx construction uses the parts Orth at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutPO.lean#L131-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutPO.lean#L131-L145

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
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
variable (A : FamIn K G Pl0 T m) (X : CxData A.fam.amb)
variable (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (P1 : Subgroup G) (ψ1 : P1 →* Kˣ)
  (Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)) (Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs))
  (Zsc : DefSub A.fam.amb → IndefScale A.fam.base)

theorem Formalism.IndefR.Cx.partsOrth_at {s : ℕ} (hOk : A.fam.Ok s) (hH : HeckeRatR A) (hst : X.zs.Stable) (P : Subgroup G)
    (ψ : P →* Kˣ) (v : InfinitePlace K) (p q : A.fam.base.Ix) (hpq : p ≠ q)
    (x : Fin ((A.fam.side P ψ X.zs).dQ A.fam.μ0) → K) (hx : x ∈ (A.fam.side P ψ X.zs).Qp A.fam.μ0 p)
    (y : Fin ((A.fam.side P ψ X.zs).dQ A.fam.μ0) → K) (hy : y ∈ (A.fam.side P ψ X.zs).Qp A.fam.μ0 q) :
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) ((A.fam.side P ψ X.zs).XQ A.fam.μ0) v x y = 0 := by sorry
