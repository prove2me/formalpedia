-- Prove2me | Theorems.hex_d1.hex_69.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_mem_matLat_iff
-- name    : Formalism.IndefR.Cx.PrincipalLevelLattice.mem_matLat_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:22:19.728287+00:00
-- url     : https://prove2.me/theorems/d169fead-71d8-54ab-80e2-d558635cda44
-- title:
--   Principal Level Lattice: mem mat Lat iff
-- statement:
--   The Principal Level Lattice construction uses the mem mat Lat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelLattice.lean#L277-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelLattice.lean#L277-L287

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

theorem Formalism.IndefR.Cx.PrincipalLevelLattice.mem_matLat_iff (h2 : X.H2 cr b) (hr : X.RATmu cr b) (t : Bs.Tup) (y : Fin ((lv (fc X.zs) b).dQ Bs.μ0) → K) :
    y ∈ matLat (X.rowMat cr b t) ((lv (fc X.zs) b).abelian₂ t) ↔
      jEEx X cr b Bs.v0.embedding y ∈ (fun z => X.iC cr b t (cpt Bs.v0.embedding z)) '' ((lv (fc X.zs) b).abelian₂ t) := by sorry
