-- Prove2me | Theorems.hex_be.hex_9d.Thm_GlobalTheory_Mem_Col2_TilX_extGL_val
-- name    : GlobalTheory.Mem.Col2.TilX.extGL_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:48:28.586111+00:00
-- url     : https://prove2.me/theorems/be9d406f-0e23-53c2-8495-36b1ac59ce02
-- title:
--   Til X: ext GL val
-- statement:
--   The Til X construction uses the ext GL val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExtMCastSuccLast.lean#L70-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExtMCastSuccLast.lean#L70-L70

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_dd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMCastSuccLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col GlobalTheory.Mem.Col2 Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TilX
variable {A : Type} [CommRing A] {N n : ℕ} (hN : N = n + 1)

theorem GlobalTheory.Mem.Col2.TilX.extGL_val (g : GL (Fin n) A) : (extGL hN g : Matrix (Fin N) (Fin N) A) = extM hN g := by sorry
