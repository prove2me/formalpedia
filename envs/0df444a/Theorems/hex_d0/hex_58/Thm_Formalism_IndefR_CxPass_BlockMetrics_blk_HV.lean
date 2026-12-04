-- Prove2me | Theorems.hex_d0.hex_58.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_HV
-- name    : Formalism.IndefR.CxPass.BlockMetrics.blk_HV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:32:09.483436+00:00
-- url     : https://prove2.me/theorems/d058cd66-1095-5968-9b14-1a935a7c0377
-- title:
--   Block Metrics: blk HV
-- statement:
--   The Block Metrics construction uses the blk HV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L378-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L378-L379

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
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
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}

theorem Formalism.IndefR.CxPass.BlockMetrics.blk_HV (B : BlockDat K G Pl0) (X : Finset (G → K)) (P : Subgroup G) (ψ : P →* Kˣ) :
    B.HV ⟨X, P, ψ⟩ = (Nat.card P : K)⁻¹ • ((B.vE ⟨X, P, ψ⟩)ᴴ * B.S.H * B.vE ⟨X, P, ψ⟩) := by sorry
