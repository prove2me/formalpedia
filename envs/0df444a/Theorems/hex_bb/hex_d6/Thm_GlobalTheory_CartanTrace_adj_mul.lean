-- Prove2me | Theorems.hex_bb.hex_d6.Thm_GlobalTheory_CartanTrace_adj_mul
-- name    : GlobalTheory.CartanTrace.adj_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:39:50.904043+00:00
-- url     : https://prove2.me/theorems/bbd6454d-f808-4368-b83f-a25f6407212d
-- title:
--   Cartan Trace: adj mul
-- statement:
--   The Cartan Trace construction uses the adj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/StarTraceHerm.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/StarTraceHerm.lean#L46-L48

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_7a.hex_45.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StarTraceHerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CartanTrace
variable {k : ℕ} {G s : Matrix (Fin k) (Fin k) ℂ}

theorem GlobalTheory.CartanTrace.adj_mul (h : IsCartanInv G s) : sᴴ * G = G * s := by sorry
