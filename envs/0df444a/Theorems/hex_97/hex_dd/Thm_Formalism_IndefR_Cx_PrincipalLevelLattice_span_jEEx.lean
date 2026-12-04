-- Prove2me | Theorems.hex_97.hex_dd.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_span_jEEx
-- name    : Formalism.IndefR.Cx.PrincipalLevelLattice.span_jEEx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:17:51.1356+00:00
-- url     : https://prove2.me/theorems/97dd3649-cb3e-569e-827e-e7da25de9e58
-- title:
--   Principal Level Lattice: span j EEx
-- statement:
--   The Principal Level Lattice construction uses the span j EEx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelLattice.lean#L43-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelLattice.lean#L43-L55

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

theorem Formalism.IndefR.Cx.PrincipalLevelLattice.span_jEEx (h2 : X.H2 cr b) (σ : K →+* ℂ) :
    Submodule.span ℂ (Set.range (jEEx X cr b σ)) = X.EEl b := by sorry
