-- Prove2me | Theorems.hex_96.hex_e7.Thm_Formalism_IndefR_Cx_types_at
-- name    : Formalism.IndefR.Cx.types_at
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:14:55.200045+00:00
-- url     : https://prove2.me/theorems/96e70b14-b220-5782-9c17-2dc3675f0e82
-- title:
--   Cx: types at
-- statement:
--   The Cx construction uses the types at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L672-L678
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L672-L678

import Mathlib
import Definitions.hex_a0.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutE
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP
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
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
variable (A : FamIn K G Pl0 T m) (X : CxData A.fam.amb)
variable (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (P1 : Subgroup G) (ψ1 : P1 →* Kˣ)
  (Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)) (Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs))
  (Zsc : DefSub A.fam.amb → IndefScale A.fam.base)

theorem Formalism.IndefR.Cx.types_at {s : ℕ} (hOk : A.fam.Ok s) (hsep : A.fam.TypesSep) (hst : X.zs.Stable) (P : Subgroup G)
    (ψ : P →* Kˣ) {C : ∀ j : Fin m, ((A.fam.L j A.fam.μ0).Pl × ℕ → K) → Prop} (hC : LiftsEig A X P ψ C)
    (hT : LiftsTyp A C) : (A.fam.side P ψ X.zs).Types := by sorry
