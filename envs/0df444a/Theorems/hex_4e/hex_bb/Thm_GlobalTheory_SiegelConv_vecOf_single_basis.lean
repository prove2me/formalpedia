-- Prove2me | Theorems.hex_4e.hex_bb.Thm_GlobalTheory_SiegelConv_vecOf_single_basis
-- name    : GlobalTheory.SiegelConv.vecOf_single_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:29.571561+00:00
-- url     : https://prove2.me/theorems/4ebbf8f1-62ed-5907-8a42-0895ca0e7946
-- title:
--   Siegel Conv: vec Of single basis
-- statement:
--   The Siegel Conv construction uses the vec Of single basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelLagrangianVecMulVecCoords.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelLagrangianVecMulVecCoords.lean#L13-L26

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_84.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulIncMLagP
import Definitions.hex_f3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLagrangianVecMulVecCoords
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
open GlobalTheory GlobalTheory.SiegelConv

theorem GlobalTheory.SiegelConv.vecOf_single_basis (F : Type) [Field F] {E : Type} [Field E] [Algebra F E] [Module.Finite F E] {n : ℕ}
    (j : Fin n) (i : Fin (Module.finrank F E)) :
    vecOf F (Pi.single (j, i) (1 : F)) = Pi.single j (Module.finBasis F E i) := by sorry
