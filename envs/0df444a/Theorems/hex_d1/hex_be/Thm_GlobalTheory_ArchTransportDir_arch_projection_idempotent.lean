-- Prove2me | Theorems.hex_d1.hex_be.Thm_GlobalTheory_ArchTransportDir_arch_projection_idempotent
-- name    : GlobalTheory.ArchTransportDir.arch_projection_idempotent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T23:30:22.872579+00:00
-- url     : https://prove2.me/theorems/d1be8b9e-44e3-57f0-baa5-1334d406f9ca
-- title:
--   Arch Transport Dir: arch projection idempotent
-- statement:
--   The Arch Transport Dir construction uses the arch projection idempotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationDarbouxCoordinates.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationDarbouxCoordinates.lean#L47-L49

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_10.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationDarbouxCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ArchTransportDir
variable (F : Type) [Field F] [NumberField F]
variable {F} {κ : Type} [Fintype κ]
local notation "toM" => InfiniteAdeleRing.ringEquiv_mixedSpace F

theorem GlobalTheory.ArchTransportDir.arch_projection_idempotent (z : mixedEmbedding.mixedSpace F) : GlobalTheory.WeilL2Words.arch1 F z = eInf F * GlobalTheory.WeilL2Words.arch1 F z := by sorry
