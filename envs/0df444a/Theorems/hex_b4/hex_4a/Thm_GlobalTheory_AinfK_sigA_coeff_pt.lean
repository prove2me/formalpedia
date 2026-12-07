-- Prove2me | Theorems.hex_b4.hex_4a.Thm_GlobalTheory_AinfK_sigA_coeff_pt
-- name    : GlobalTheory.AinfK.sigA_coeff_pt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:32:55.870603+00:00
-- url     : https://prove2.me/theorems/b44a19e6-83cc-5e1b-bb5d-6f0eecd69e61
-- title:
--   Ainf K: sig A coeff pt
-- statement:
--   The Ainf K construction uses the sig A coeff pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfInAMul.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfInAMul.lean#L17-L19

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AinfK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)

theorem GlobalTheory.AinfK.sigA_coeff_pt (l : ℕ) [Fact l.Prime] (g : Per.Gq l) (w : Per.Ainf l) (n : ℕ) :
    (Per.σA g w).coeff n = Per.σF g (w.coeff n) := by sorry
