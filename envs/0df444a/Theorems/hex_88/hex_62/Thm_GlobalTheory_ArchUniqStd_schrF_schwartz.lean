-- Prove2me | Theorems.hex_88.hex_62.Thm_GlobalTheory_ArchUniqStd_schrF_schwartz
-- name    : GlobalTheory.ArchUniqStd.schrF_schwartz
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:59:45.552536+00:00
-- url     : https://prove2.me/theorems/8862617a-80ff-59fd-9f47-3e9b85ba17c0
-- title:
--   Arch Uniq Std: schr F schwartz
-- statement:
--   The Arch Uniq Std construction uses the schr F schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzHadamardLemma.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzHadamardLemma.lean#L22-L25

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_42.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivRemCompLe
import Definitions.hex_15.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesSchwartzReal
import Definitions.hex_14.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzVanishingDecompositionStatement
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzHadamardLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap Matrix TensorProduct Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchUniq
noncomputable section
open GlobalTheory GlobalTheory.ArchUniqStd
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.ArchUniqStd.schrF_schwartz [FiniteDimensional ℝ V] {P : V → V → ℝ} (h : IsPairing P) (w : V × V) (f : 𝓢(V, ℂ)) :
    ∃ g : 𝓢(V, ℂ), ⇑g = schrF P w ⇑f := by sorry
