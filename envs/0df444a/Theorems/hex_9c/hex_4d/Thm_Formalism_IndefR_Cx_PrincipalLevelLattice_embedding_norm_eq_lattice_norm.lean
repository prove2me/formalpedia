-- Prove2me | Theorems.hex_9c.hex_4d.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_embedding_norm_eq_lattice_norm
-- name    : Formalism.IndefR.Cx.PrincipalLevelLattice.embedding_norm_eq_lattice_norm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:16:07.138052+00:00
-- url     : https://prove2.me/theorems/9c4d748c-04ca-55fd-9d61-f2b675d58720
-- title:
--   Principal Level Lattice: embedding norm eq lattice norm
-- statement:
--   The Principal Level Lattice construction uses the embedding norm eq lattice norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelLattice.lean#L239-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelLattice.lean#L239-L242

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

theorem Formalism.IndefR.Cx.PrincipalLevelLattice.embedding_norm_eq_lattice_norm (h2 : X.H2 cr b) (I : RowsId X b c E) (hn : 0 < X.nP b) (σ : K →+* ℂ) (hc : ∀ a, Bs.v0.embedding a = c (σ a))
    (x : (principalHermitianLattice X cr b).V) :
    Formalism.HermitianLatticesTheory.normAt (principalHermitianLattice X cr b).b (principalHermitianLattice X cr b).X (InfinitePlace.mk σ) x = ‖jEE X cr b h2 I hn σ hc x‖ := by sorry
