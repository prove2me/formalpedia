-- Prove2me | Theorems.hex_5a.hex_37.Thm_GlobalTheory_VacLine_vacProd_ne_zero_somewhere
-- name    : GlobalTheory.VacLine.vacProd_ne_zero_somewhere
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:15:54.698761+00:00
-- url     : https://prove2.me/theorems/5a37b4f9-df24-5626-b8ae-d0a2211c277d
-- title:
--   Vac Line: vac Prod ne zero somewhere
-- statement:
--   The Vac Line construction uses the vac Prod ne zero somewhere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumProductExistsNonzero.lean#L9-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumProductExistsNonzero.lean#L9-L50

import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_2d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumProductExistsNonzero
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.FinComm GlobalTheory.VacLine
open GlobalTheory GlobalTheory.VacLine

theorem GlobalTheory.VacLine.vacProd_ne_zero_somewhere : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} (vac : ∀ v : Pl F, (κ → Fv F v) → ℂ), (∀ v, vac v ≠ 0) →
    (∀ᶠ v in cofinite, vac v = indO v) → ∃ y : κ → Af F, vacProd vac y ≠ 0 := by sorry
