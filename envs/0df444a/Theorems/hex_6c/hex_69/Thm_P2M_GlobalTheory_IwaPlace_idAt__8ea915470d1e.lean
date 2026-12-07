-- Prove2me | Theorems.hex_6c.hex_69.Thm_P2M_GlobalTheory_IwaPlace_idAt__8ea915470d1e
-- name    : P2M_GlobalTheory_IwaPlace_idAt__8ea915470d1e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:27:33.292617+00:00
-- url     : https://prove2.me/theorems/6c696fd1-6f71-57d9-b427-8349ad37c6ac
-- title:
--   P2 M Global Theory Iwa Place id At  8ea915470d1e: P2 M Global Theory Iwa Place id At  8ea915470d1e
-- statement:
--   The P2 M Global Theory Iwa Place id At  8ea915470d1e construction uses the P2 M Global Theory Iwa Place id At  8ea915470d1e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIntegralTraceIdempotentAtTamePlace.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIntegralTraceIdempotentAtTamePlace.lean#L18-L32

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_37.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlaces
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_46.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralTraceIdempotentAtTamePlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.IwaPlace
variable {D : D7}
open GlobalTheory.SelfDualAt

theorem P2M_GlobalTheory_IwaPlace_idAt__8ea915470d1e (v : Pl D) : algebraMap (AF D.host.F) (AE D) (cP (· = v)) ∈ idAt D (· = v) := by sorry

alias «GlobalTheory».«IwaPlace».«idAt₂» := P2M_GlobalTheory_IwaPlace_idAt__8ea915470d1e
