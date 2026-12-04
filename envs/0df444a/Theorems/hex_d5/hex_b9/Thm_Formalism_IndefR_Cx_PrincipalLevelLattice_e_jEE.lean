-- Prove2me | Theorems.hex_d5.hex_b9.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_e_jEE
-- name    : Formalism.IndefR.Cx.PrincipalLevelLattice.e_jEE
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:44:57.783741+00:00
-- url     : https://prove2.me/theorems/d5b931e8-9429-5a26-b5e7-ed0dc1032e04
-- title:
--   Principal Level Lattice: e j EE
-- statement:
--   The Principal Level Lattice construction uses the e j EE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelLattice.lean#L158-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelLattice.lean#L158-L160

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_54.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Cx.PrincipalLevelLattice
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
variable {X b} {c : ℂ →+* ℂ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (X b)

theorem Formalism.IndefR.Cx.PrincipalLevelLattice.e_jEE (h2 : X.H2 cr b) (I : RowsId X b c E) (hn : 0 < X.nP b) (σ : K →+* ℂ) (hc : ∀ a, Bs.v0.embedding a = c (σ a))
    (x : Fin ((lv (fc X.zs) b).dQ Bs.μ0) → K) : I.e (jEE X cr b h2 I hn σ hc x) = jEEx X cr b Bs.v0.embedding x := by sorry
