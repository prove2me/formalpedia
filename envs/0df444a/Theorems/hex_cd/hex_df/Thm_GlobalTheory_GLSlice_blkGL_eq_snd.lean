-- Prove2me | Theorems.hex_cd.hex_df.Thm_GlobalTheory_GLSlice_blkGL_eq_snd
-- name    : GlobalTheory.GLSlice.blkGL_eq_snd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:46:52.859234+00:00
-- url     : https://prove2.me/theorems/cddf1366-e156-5208-ba3e-f7481d451d54
-- title:
--   GLSlice: blk GL eq snd
-- statement:
--   The GLSlice construction uses the blk GL eq snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransposeMulIncl.lean#L140-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransposeMulIncl.lean#L140-L142

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMulIncl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.GLSlice
variable {R S : Type} [CommRing R] [CommRing S] {a b : ℕ}
open GlobalTheory.LeviGA

theorem GlobalTheory.GLSlice.blkGL_eq_snd {r : ℕ} (h : r ≤ a) (m₁ : GL (Fin r) R) (m₂ : GL (Fin (a - r)) R) :
    blkGL h (m₁, m₂) = blkGL h (m₁, 1) * embGL (sndIx h) m₂ := by sorry
