-- Prove2me | Theorems.hex_d5.hex_ef.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_RR_mem_span
-- name    : Formalism.IndefR.Cx.PrincipalLevelLattice.RR_mem_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:15:47.660594+00:00
-- url     : https://prove2.me/theorems/d5efaa44-06b1-5b5b-b6b8-0c6f496bc67b
-- title:
--   Principal Level Lattice: RR mem span
-- statement:
--   The Principal Level Lattice construction uses the RR mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelLattice.lean#L326-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelLattice.lean#L326-L340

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

theorem Formalism.IndefR.Cx.PrincipalLevelLattice.RR_mem_span (hW : (lv (fc X.zs) b).WF) (h0 : X.H0) (h2 : X.H2 cr b) (hr : X.RATmu cr b)
    (x : Fin ((lv (fc X.zs) b).dQ Bs.μ0) → K) :
    x ∈ (principalHermitianLattice X cr b).L ↔ ∀ w : HeightOneSpectrum (𝓞 K), ∃ d : 𝓞 K, d ∉ w.asIdeal ∧
      d • x ∈ Submodule.span (𝓞 K) {y | jEEx X cr b Bs.v0.embedding y ∈
        (fun z => X.iC cr b (X.μ w) (cpt Bs.v0.embedding z)) '' ((lv (fc X.zs) b).abelian₂ (X.μ w))} := by sorry
