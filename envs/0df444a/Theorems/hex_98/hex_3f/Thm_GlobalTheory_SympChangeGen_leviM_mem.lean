-- Prove2me | Theorems.hex_98.hex_3f.Thm_GlobalTheory_SympChangeGen_leviM_mem
-- name    : GlobalTheory.SympChangeGen.leviM_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:05:47.421671+00:00
-- url     : https://prove2.me/theorems/983f858e-b9a9-52ca-b0af-215457706b10
-- title:
--   Symp Change Gen: levi M mem
-- statement:
--   The Symp Change Gen construction uses the levi M mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticGroupGeneratedByElementary.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticGroupGeneratedByElementary.lean#L21-L23

import Mathlib
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymp
import Definitions.hex_ee.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGroupGeneratedByElementary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.SympChangeGen
open Matrix GlobalTheory.SympChange
variable {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.SympChangeGen.leviM_mem (A : Matrix κ κ K) (h : IsUnit A.det) :
    leviM A ∈ Submonoid.closure (gens (F := K) (κ := κ)) := by sorry
