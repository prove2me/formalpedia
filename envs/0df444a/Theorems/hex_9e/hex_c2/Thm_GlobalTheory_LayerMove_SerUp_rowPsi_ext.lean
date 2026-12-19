-- Prove2me | Theorems.hex_9e.hex_c2.Thm_GlobalTheory_LayerMove_SerUp_rowPsi_ext
-- name    : GlobalTheory.LayerMove.SerUp.rowPsi_ext
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:50:41.058049+00:00
-- url     : https://prove2.me/theorems/9ec281f5-e52b-53af-9e1b-d71b3032d2ec
-- title:
--   Ser Up: row Psi ext
-- statement:
--   The Ser Up construction uses the row Psi ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowsSameGeometricHalf.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowsSameGeometricHalf.lean#L16-L17

import Mathlib
import Definitions.hex_43.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChoiceSide
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CongrFunHeq
import Definitions.hex_d6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassSumEq
import Definitions.hex_9f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowsSameGeometricHalf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.SeriesTie GlobalTheory.ExportSeries NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem GlobalTheory.Mem.R3.Tr GlobalTheory.HeightCounting.SerCopy
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
open GlobalTheory GlobalTheory.LayerMove GlobalTheory.LayerMove.SerUp

theorem GlobalTheory.LayerMove.SerUp.rowPsi_ext {D : D7} {V : HSp D} {n : ℕ} {p q : principalLevelFrame.RowPsi V n} (h : p.ψ = q.ψ) : p = q := by sorry
