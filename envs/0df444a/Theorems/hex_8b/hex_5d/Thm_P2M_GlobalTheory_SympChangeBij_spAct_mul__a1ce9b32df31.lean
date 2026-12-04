-- Prove2me | Theorems.hex_8b.hex_5d.Thm_P2M_GlobalTheory_SympChangeBij_spAct_mul__a1ce9b32df31
-- name    : P2M_GlobalTheory_SympChangeBij_spAct_mul__a1ce9b32df31
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:06:50.978767+00:00
-- url     : https://prove2.me/theorems/8b5d3c9a-10f4-566c-9a20-d4018d57756e
-- title:
--   P2 M Global Theory Symp Change Bij sp Act mul  a1ce9b32df31: P2 M Global Theory Symp Change Bij sp Act mul  a1ce9b32df31
-- statement:
--   The P2 M Global Theory Symp Change Bij sp Act mul  a1ce9b32df31 construction uses the P2 M Global Theory Symp Change Bij sp Act mul  a1ce9b32df31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasOpBOfMemClosure.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasOpBOfMemClosure.lean#L24-L29

import Mathlib
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymp
import Definitions.hex_12.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasOpBOfMemClosure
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
open GlobalTheory GlobalTheory.SympChangeBij
open GlobalTheory.SympChange
variable {F : Type} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]

theorem P2M_GlobalTheory_SympChangeBij_spAct_mul__a1ce9b32df31 {R : Type} [CommRing R] [Algebra F R] (G G' : Matrix (κ ⊕ κ) (κ ⊕ κ) F) (w : (κ → R) × (κ → R)) :
    spAct (G * G') w = spAct G (spAct G' w) := by sorry

alias «GlobalTheory».«SympChangeBij».«spAct_mul'» := P2M_GlobalTheory_SympChangeBij_spAct_mul__a1ce9b32df31
