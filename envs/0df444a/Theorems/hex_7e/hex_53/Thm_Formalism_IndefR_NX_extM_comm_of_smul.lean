-- Prove2me | Theorems.hex_7e.hex_53.Thm_Formalism_IndefR_NX_extM_comm_of_smul
-- name    : Formalism.IndefR.NX.extM_comm_of_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:44:26.167754+00:00
-- url     : https://prove2.me/theorems/7e53c578-e3a6-5e4c-acf1-fdccad497c1b
-- title:
--   NX: ext M comm of smul
-- statement:
--   The NX construction uses the ext M comm of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HkSplit.lean#L100-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HkSplit.lean#L100-L112

import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_72.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HkSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {S S' R : Type} [CommRing S] [CommRing S'] [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.IndefR.NX.extM_comm_of_smul (ι : S →ₙ+* R) (M : Matrix n n R) (hM : ι 1 • M = ι 1 • (1 : Matrix n n R))
    (A : Matrix n n S) : M * extM ι A = extM ι A * M := by sorry
