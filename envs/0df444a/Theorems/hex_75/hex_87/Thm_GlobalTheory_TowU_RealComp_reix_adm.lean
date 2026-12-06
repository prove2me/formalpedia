-- Prove2me | Theorems.hex_75.hex_87.Thm_GlobalTheory_TowU_RealComp_reix_adm
-- name    : GlobalTheory.TowU.RealComp.reix_adm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:10:05.319566+00:00
-- url     : https://prove2.me/theorems/7587bf88-76b3-5936-9d99-e24747df9ff7
-- title:
--   Real Comp: reix adm
-- statement:
--   The Real Comp construction uses the reix adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxChangeRealisedCompAndReindex.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxChangeRealisedCompAndReindex.lean#L111-L116

import Mathlib
import Definitions.hex_8c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DblActId
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_ac.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzConjMem
import Definitions.hex_72.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxChangeRealisedCompAndReindex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.TowU
noncomputable section
open GlobalTheory GlobalTheory.TowU GlobalTheory.TowU.RealComp
open IsDedekindDomain
variable {F : Type} [Field F] [NumberField F]
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem GlobalTheory.TowU.RealComp.reix_adm (e : κ' ≃ κ) {l : ((κ' → AF F) → ℂ) →ₗ[ℂ] ℂ} (hl : l ∈ (adeleClass F).adm κ') :
    l ∘ₗ reix e ∈ (adeleClass F).adm κ := by sorry
