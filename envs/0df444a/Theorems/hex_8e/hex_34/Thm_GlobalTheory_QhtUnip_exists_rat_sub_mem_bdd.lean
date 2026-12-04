-- Prove2me | Theorems.hex_8e.hex_34.Thm_GlobalTheory_QhtUnip_exists_rat_sub_mem_bdd
-- name    : GlobalTheory.QhtUnip.exists_rat_sub_mem_bdd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:05:47.074918+00:00
-- url     : https://prove2.me/theorems/8e348ca0-3b27-5432-b4d1-88c8171442cd
-- title:
--   Qht Unip: exists rat sub mem bdd
-- statement:
--   The Qht Unip construction uses the exists rat sub mem bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedAdelesModGlobalElements.lean#L64-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedAdelesModGlobalElements.lean#L64-L94

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_fe.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedAdelesModGlobalElements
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.QhtUnip
open GlobalTheory.AdelicU GlobalTheory.QhtUnip.ApproxBdd

theorem GlobalTheory.QhtUnip.exists_rat_sub_mem_bdd : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (ι : Type) (z : ι → AE F E), ∃ e : ι → E, (fun t => z t - inclR (F := F) (AF F) (e t)) ∈ Bdd F E ι := by sorry
