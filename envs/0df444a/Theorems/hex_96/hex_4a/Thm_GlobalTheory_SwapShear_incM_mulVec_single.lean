-- Prove2me | Theorems.hex_96.hex_4a.Thm_GlobalTheory_SwapShear_incM_mulVec_single
-- name    : GlobalTheory.SwapShear.incM_mulVec_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:33:09.142734+00:00
-- url     : https://prove2.me/theorems/964a0f64-dd15-5dde-8017-fb9e8c0e67ab
-- title:
--   Swap Shear: inc M mul Vec single
-- statement:
--   The Swap Shear construction uses the inc M mul Vec single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBReducedTripleFirst.lean#L135-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBReducedTripleFirst.lean#L135-L137

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_70.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdapted
import Definitions.hex_d1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewGood
import Definitions.hex_c8.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBReducedTripleFirst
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
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.SwapShear
open GlobalTheory.LeviPlane
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SwapShear.incM_mulVec_single {m k : ℕ} (K : Matrix (Fin m) (Fin k) E) (j : Fin k) :
    incM F K *ᵥ Pi.single j 1 = incV F (K *ᵥ Pi.single j 1) := by sorry
