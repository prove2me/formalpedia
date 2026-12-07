-- Prove2me | Theorems.hex_a2.hex_b0.Thm_GlobalTheory_LeviUniqueCartan_incV_smul
-- name    : GlobalTheory.LeviUniqueCartan.incV_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:47:21.08664+00:00
-- url     : https://prove2.me/theorems/a2b02fe2-8771-524a-8bfb-7a18d61382d5
-- title:
--   Levi Unique Cartan: inc V smul
-- statement:
--   The Levi Unique Cartan construction uses the inc V smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviIsoPlaneUnique.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviIsoPlaneUnique.lean#L48-L49

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_b7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviIsoPlaneUnique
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviUniqueCartan
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n' : ℕ}

theorem GlobalTheory.LeviUniqueCartan.incV_smul (s : E) (a : Fin n' → E) : incV F (s • a) = inclR (F := F) (AF F) s • incV F a := by sorry
