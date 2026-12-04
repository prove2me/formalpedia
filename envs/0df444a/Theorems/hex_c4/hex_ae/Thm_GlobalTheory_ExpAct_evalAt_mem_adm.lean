-- Prove2me | Theorems.hex_c4.hex_ae.Thm_GlobalTheory_ExpAct_evalAt_mem_adm
-- name    : GlobalTheory.ExpAct.evalAt_mem_adm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:36:04.865379+00:00
-- url     : https://prove2.me/theorems/c4aebd21-8b38-5d76-835d-26c90fbe18e6
-- title:
--   Exp Act: eval At mem adm
-- statement:
--   The Exp Act construction uses the eval At mem adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakExponentialActionOnFockVectors.lean#L148-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakExponentialActionOnFockVectors.lean#L148-L154

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_65.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakExponentialActionOnFockVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ExpAct
open Matrix NumberField IsDedekindDomain
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open scoped Classical

theorem GlobalTheory.ExpAct.evalAt_mem_adm (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ]
    (p : κ → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F) : evalAt p ∈ (GlobalTheory.WeilM.adeleClass F).adm κ := by sorry
