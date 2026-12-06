-- Prove2me | Theorems.hex_8c.hex_7d.Thm_GlobalTheory_ArchTransportDir_archimedean_map_add
-- name    : GlobalTheory.ArchTransportDir.archimedean_map_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:30:15.2879+00:00
-- url     : https://prove2.me/theorems/8c7d2f6e-16ea-50ee-8741-a8a543791ef2
-- title:
--   Arch Transport Dir: archimedean map add
-- statement:
--   The Arch Transport Dir construction uses the archimedean map add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationDarbouxCoordinates.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationDarbouxCoordinates.lean#L37-L40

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

theorem GlobalTheory.ArchTransportDir.archimedean_map_add (z z' : mixedEmbedding.mixedSpace F) :
    GlobalTheory.WeilL2Words.arch1 F (z + z') = GlobalTheory.WeilL2Words.arch1 F z + GlobalTheory.WeilL2Words.arch1 F z' := by sorry
