-- Prove2me | Theorems.hex_ae.hex_45.Thm_GlobalTheory_GLSlice_extN_single
-- name    : GlobalTheory.GLSlice.extN_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:47:18.847475+00:00
-- url     : https://prove2.me/theorems/ae456b22-90d0-5f3e-87f7-0a22d6da749a
-- title:
--   GLSlice: ext N single
-- statement:
--   The GLSlice construction uses the ext N single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransposeMulIncl.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransposeMulIncl.lean#L55-L66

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

theorem GlobalTheory.GLSlice.extN_single (f : Fin b ↪ Fin a) (p q : Fin b) (x : R) :
    extN R f (Matrix.single p q x) = Matrix.single (f p) (f q) x := by sorry
