-- Prove2me | Theorems.hex_7e.hex_b3.Thm_Formalism_IndefR_U2_good_inf_eigSum_le
-- name    : Formalism.IndefR.U2.good_inf_eigSum_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:06:31.440158+00:00
-- url     : https://prove2.me/theorems/7eb357af-6bf8-5d0b-a25c-9d3ce6ea7f9a
-- title:
--   U2: good inf eig Sum le
-- statement:
--   The U2 construction uses the good inf eig Sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/NormalDecomposition/PairingCommutesLiftOperators.lean#L127-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/NormalDecomposition/PairingCommutesLiftOperators.lean#L127-L152

import Mathlib
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_3b.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_MajAtEqZeroOfMemQpOfNe
import Definitions.hex_70.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good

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

theorem Formalism.IndefR.U2.good_inf_eigSum_le {I A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    {op : I → Module.End ℂ A} (hc : Formalism.L2.Col.PairComm op) {good : Submodule ℂ A} {Ix : Set (I → ℂ)}
    (hD : OrthDecomp op good Ix) (S : (I → ℂ) → Prop) :
    good ⊓ Formalism.L2.Col.eigSum op S ≤ ⨆ c ∈ {c | c ∈ Ix ∧ S c}, eigPart op c ⊓ good := by sorry
