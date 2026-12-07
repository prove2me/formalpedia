-- Prove2me | Theorems.hex_5f.hex_9c.Thm_GlobalTheory_T_vacuum_product_exists_nonzero
-- name    : GlobalTheory.T.vacuum_product_exists_nonzero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:18:23.776134+00:00
-- url     : https://prove2.me/theorems/5f9cb770-f10d-51b3-825f-45ad4b039366
-- title:
--   T: vacuum product exists nonzero
-- statement:
--   The T construction uses the vacuum product exists nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumProductExistsNonzeroStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumProductExistsNonzeroStatement.lean#L10-L12

import Mathlib
import Definitions.hex_2d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumProductExistsNonzero
import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_32.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumProductExistsNonzeroStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.vacuum_product_exists_nonzero : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} (vac : ∀ v : Pl F, (κ → Fv F v) → ℂ), (∀ v, vac v ≠ 0) →
    (∀ᶠ v in cofinite, vac v = indO v) → ∃ y : κ → Af F, vacProd vac y ≠ 0 := by sorry
