-- Prove2me | Theorems.hex_ad.hex_83.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_exists_twist
-- name    : Formalism.IndefR.Cx.PrincipalLevelLattice.exists_twist
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:16:06.614782+00:00
-- url     : https://prove2.me/theorems/ad83f443-60dd-577d-9ade-6fd7c0f9eea7
-- title:
--   Principal Level Lattice: exists twist
-- statement:
--   The Principal Level Lattice construction uses the exists twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelLattice.lean#L128-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelLattice.lean#L128-L136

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

theorem Formalism.IndefR.Cx.PrincipalLevelLattice.exists_twist (σ : K →+* ℂ) (hv : InfinitePlace.mk σ = Bs.v0) :
    ∃ c : ℂ →+* ℂ, (c = RingHom.id ℂ ∨ c = starRingEnd ℂ) ∧ ∀ a, Bs.v0.embedding a = c (σ a) := by sorry
