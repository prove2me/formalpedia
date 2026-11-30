-- Prove2me | Theorems.hex_bb.hex_61.Thm_GlobalTheory_CompactDS_hasModel_fund
-- name    : GlobalTheory.CompactDS.hasModel_fund
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:49:02.412175+00:00
-- url     : https://prove2.me/theorems/bb61a44f-bc91-5079-b7f5-24bd318501a9
-- title:
--   Compact DS: has Model fund
-- statement:
--   The Compact DS construction uses the has Model fund property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasModelOfAntitone.lean#L249-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasModelOfAntitone.lean#L249-L318

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct InnerProductSpace Kronecker
open GlobalTheory GlobalTheory.CompactDS
variable {N : ℕ}

theorem GlobalTheory.CompactDS.hasModel_fund {k : ℕ} (hk : k ≤ N) :
    HasModel (∑ t : Fin k, (Pi.single (Fin.castLE hk t) 1 : Fin N → ℝ)) := by sorry
