-- Prove2me | Theorems.hex_d4.hex_6b.Thm_GlobalTheory_SUSplit_inv_smul_mem_SUset
-- name    : GlobalTheory.SUSplit.inv_smul_mem_SUset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:44:02.676157+00:00
-- url     : https://prove2.me/theorems/d46b05e5-73ea-552b-beba-6f22afd141cf
-- title:
--   SUSplit: inv smul mem SUset
-- statement:
--   The SUSplit construction uses the inv smul mem SUset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryToSpecialUnitaryLocal.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryToSpecialUnitaryLocal.lean#L64-L69

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_c7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUSplit
variable {n : ℕ}

theorem GlobalTheory.SUSplit.inv_smul_mem_SUset {ε : Fin n → Bool} {x : Matrix (Fin n) (Fin n) ℂ} {c : ℂ} (hx : x ∈ UJset ε)
    (hc : ‖c‖ = 1) (hpow : c ^ n = x.det) : c⁻¹ • x ∈ SUset ε := by sorry
