-- Prove2me | Theorems.hex_a8.hex_f7.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_pull_spec1
-- name    : Formalism.L2.GlobalTheoryTheory.HLatOps.pull_spec1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:41:03.454274+00:00
-- url     : https://prove2.me/theorems/a8f70e23-dcf9-5245-b644-b4f4211cfa9d
-- title:
--   HLat Ops: pull spec1
-- statement:
--   The HLat Ops construction uses the pull spec1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/HLatOpsP.lean#L463-L475
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/HLatOpsP.lean#L463-L475

import Definitions.hex_55.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOps
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.L2.GlobalTheoryTheory.HLatOps.pull_spec1 (B : HLat K) {W κ : Type} [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
    [IsScalarTower (𝓞 K) K W] [Fintype κ] [DecidableEq κ] (c : Basis κ K W) (f : W →ₗ[K] B.V)
    (hB : FrameOK B) (hf : Function.Injective f) :
    FrameOK (pull B c f) ∧
    (∀ v (x y : W), majAt (pull B c f).b (pull B c f).X v x y = majAt B.b B.X v (f x) (f y)) ∧
    (∀ v (x : W), normAt (pull B c f).b (pull B c f).X v x = normAt B.b B.X v (f x)) := by sorry
