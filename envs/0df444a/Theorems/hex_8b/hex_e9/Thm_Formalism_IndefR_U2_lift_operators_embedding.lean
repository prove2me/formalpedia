-- Prove2me | Theorems.hex_8b.hex_e9.Thm_Formalism_IndefR_U2_lift_operators_embedding
-- name    : Formalism.IndefR.U2.lift_operators_embedding
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:06:08.617304+00:00
-- url     : https://prove2.me/theorems/8be9e432-39b8-5eee-9f64-29c66046f384
-- title:
--   U2: lift operators embedding
-- statement:
--   The U2 construction uses the lift operators embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/NormalDecomposition/PairingCommutesLiftOperators.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/NormalDecomposition/PairingCommutesLiftOperators.lean#L21-L23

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

theorem Formalism.IndefR.U2.lift_operators_embedding (hK : X.KFormL) (j : Fin m) (i : (A3.liftI j A3.A.fam.μ0).OpIx) (x : A3.fam3.amb3.FL j A3.A.fam.μ0) :
    liftHeckeOperators A3 X j i (X.jL j A3.A.fam.μ0 x) = X.jL j A3.A.fam.μ0 ((A3.liftI j A3.A.fam.μ0).opAll i x) := by sorry
