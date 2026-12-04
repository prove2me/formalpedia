-- Prove2me | Theorems.hex_52.hex_d0.Thm_Formalism_IndefR_U2_ext_jL
-- name    : Formalism.IndefR.U2.ext_jL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:06:50.839656+00:00
-- url     : https://prove2.me/theorems/52d0c5a3-3b92-54fb-9db8-90faf5f944fd
-- title:
--   U2: ext j L
-- statement:
--   The U2 construction uses the ext j L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/NormalDecomposition/PairingCommutesLiftOperators.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/NormalDecomposition/PairingCommutesLiftOperators.lean#L25-L28

import Mathlib
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_3b.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_MajAtEqZeroOfMemQpOfNe
import Definitions.hex_70.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.U2
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col Formalism.IndefR.Cx Formalism.IndefR.CxPass
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
variable {A3 : FamIn3 K G Pl0 I0 Ty T m} {X : CxData A3.fam3.amb3}

theorem Formalism.IndefR.U2.ext_jL (hK : X.KFormL) (j : Fin m) {f g : Module.End ℂ (X.FLC j A3.A.fam.μ0)}
    (h : ∀ x, f (X.jL j A3.A.fam.μ0 x) = g (X.jL j A3.A.fam.μ0 x)) : f = g := by sorry
