-- Prove2me | Theorems.hex_b5.hex_31.Thm_GlobalTheory_WeilCont_adeleJoin_zero_zero
-- name    : GlobalTheory.WeilCont.adeleJoin_zero_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T09:18:06.528751+00:00
-- url     : https://prove2.me/theorems/b531e610-3943-5a9c-bed9-fcec3cf06192
-- title:
--   Weil Cont: adele Join zero zero
-- statement:
--   The Weil Cont construction uses the adele Join zero zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalFiniteDimFinitePartsWeilOperators.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalFiniteDimFinitePartsWeilOperators.lean#L23-L27

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiagStatement
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_60.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicAdelicSchwartzFiniteCosetDecompositionStatement
import Definitions.hex_5f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactFiniteAdeleAnnihilatorStdCharStatement
import Definitions.hex_8a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupsSchroedingerFixStandardCharStatement
import Definitions.hex_5d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNhdsTransportedActionFiniteOpenSubgroupsStatement
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFiniteDimFinitePartsWeilOperators
import Theorems.hex_e3.hex_a9.Thm_GlobalTheory_WeilTransNbhd_adeleJoin_zero_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.WeilCont

theorem GlobalTheory.WeilCont.adeleJoin_zero_zero (F : Type) [Field F] [NumberField F] (κ : Type) :
    adeleJoin F (0 : κ → mixedEmbedding.mixedSpace F) 0 = 0 := by sorry
