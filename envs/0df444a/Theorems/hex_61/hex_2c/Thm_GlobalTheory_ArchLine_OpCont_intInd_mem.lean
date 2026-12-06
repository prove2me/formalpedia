-- Prove2me | Theorems.hex_61.hex_2c.Thm_GlobalTheory_ArchLine_OpCont_intInd_mem
-- name    : GlobalTheory.ArchLine.OpCont.intInd_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:59:27.979814+00:00
-- url     : https://prove2.me/theorems/612c19d3-35a1-59dc-8f97-8cd618ce9090
-- title:
--   Op Cont: int Ind mem
-- statement:
--   The Op Cont construction uses the int Ind mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousOneParameterArchimedeanWeilOperator.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousOneParameterArchimedeanWeilOperator.lean#L26-L39

import Mathlib
import Definitions.hex_e1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchActOne
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_39.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousOneParameterArchimedeanWeilOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord GlobalTheory.ArchLine
open scoped Matrix Classical SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.ArchLine GlobalTheory.ArchLine.OpCont

theorem GlobalTheory.ArchLine.OpCont.intInd_mem {F : Type} [Field F] [NumberField F] (κ : Type) [Fintype κ] :
    intInd (F := F) κ ∈ SB (κ → FiniteAdeleRing (𝓞 F) F) := by sorry
