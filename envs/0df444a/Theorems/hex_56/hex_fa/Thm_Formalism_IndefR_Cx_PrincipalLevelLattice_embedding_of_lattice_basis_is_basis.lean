-- Prove2me | Theorems.hex_56.hex_fa.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_embedding_of_lattice_basis_is_basis
-- name    : Formalism.IndefR.Cx.PrincipalLevelLattice.embedding_of_lattice_basis_is_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:16:17.377572+00:00
-- url     : https://prove2.me/theorems/56fa42ff-1161-5ae2-bb13-638c907cd711
-- title:
--   Principal Level Lattice: embedding of lattice basis is basis
-- statement:
--   The Principal Level Lattice construction uses the embedding of lattice basis is basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelLattice.lean#L244-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelLattice.lean#L244-L248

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

theorem Formalism.IndefR.Cx.PrincipalLevelLattice.embedding_of_lattice_basis_is_basis (h2 : X.H2 cr b) (I : RowsId X b c E) (hn : 0 < X.nP b) (σ : K →+* ℂ)
    (hc : ∀ a, Bs.v0.embedding a = c (σ a)) :
    LinearIndependent ℂ (fun i => jEE X cr b h2 I hn σ hc ((principalHermitianLattice X cr b).b i)) ∧
      Submodule.span ℂ (Set.range (fun i => jEE X cr b h2 I hn σ hc ((principalHermitianLattice X cr b).b i))) = ⊤ := by sorry
