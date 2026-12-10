-- Prove2me | Theorems.hex_89.hex_56.Thm_GlobalTheory_WeilTransNbhd_finIdem_smul_adeleJoin
-- name    : GlobalTheory.WeilTransNbhd.finIdem_smul_adeleJoin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T05:38:19.213939+00:00
-- url     : https://prove2.me/theorems/89568e0c-8f10-56ea-ba1b-2e4feb322d7c
-- title:
--   Weil Trans Nbhd: fin Idem smul adele Join
-- statement:
--   The Weil Trans Nbhd construction uses the fin Idem smul adele Join property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNhdsTransportedActionFinitePointPreimage.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNhdsTransportedActionFinitePointPreimage.lean#L80-L82

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_fc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumCMPreservesSchwartzHeisenberStatement
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_e3.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FundamentalEquivalence_FundamentalContinuity_AdelicIsomorphismStatement
import Definitions.hex_5b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNhdsTransportedActionFinitePointPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
noncomputable section
open Topology Filter
open GlobalTheory GlobalTheory.WeilTransNbhd
variable (F : Type) [Field F] [NumberField F]
variable {F}

theorem GlobalTheory.WeilTransNbhd.finIdem_smul_adeleJoin {κ : Type} (x : κ → FiniteAdeleRing (𝓞 F) F) :
    finIdem F • GlobalTheory.WeilCont.adeleJoin F 0 x = GlobalTheory.WeilCont.adeleJoin F 0 x := by sorry
