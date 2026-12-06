-- Prove2me | Theorems.hex_9b.hex_da.Thm_GlobalTheory_ArchDecay_word_nil
-- name    : GlobalTheory.ArchDecay.word_nil
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T22:33:26.955344+00:00
-- url     : https://prove2.me/theorems/9bda84b5-7f97-5488-af8d-a89c77000f4d
-- title:
--   Arch Decay: word nil
-- statement:
--   The Arch Decay construction uses the word nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WordAppend.lean#L44-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WordAppend.lean#L44-L44

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Theorems.hex_8e.hex_58.Thm_GlobalTheory_ShuffleAlgebra_word_nil
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SmVec.word_nil


set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchDecay
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ArchDecay.word_nil (f : (κ → AF F) → ℂ) : word F [] f = f := by sorry

attribute [defeq] GlobalTheory.ArchDecay.word_nil
