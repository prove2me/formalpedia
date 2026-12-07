-- Prove2me | Theorems.hex_84.hex_8b.Thm_GlobalTheory_MaxCptFrame_exp_unitary_of_skew
-- name    : GlobalTheory.MaxCptFrame.exp_unitary_of_skew
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:05:50.222799+00:00
-- url     : https://prove2.me/theorems/848b83ca-dd74-5004-ab36-113029473478
-- title:
--   Max Cpt Frame: exp unitary of skew
-- statement:
--   The Max Cpt Frame construction uses the exp unitary of skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSignatureBasisMaxCompact.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSignatureBasisMaxCompact.lean#L12-L15

import Mathlib
import Definitions.hex_c5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactConjugate
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_fe.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSignatureBasisMaxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct
open GlobalTheory GlobalTheory.MaxCptFrame

theorem GlobalTheory.MaxCptFrame.exp_unitary_of_skew {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : Xᴴ = -X) (s : ℝ) :
    (NormedSpace.exp (s • X))ᴴ * NormedSpace.exp (s • X) = 1 := by sorry
