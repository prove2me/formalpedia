-- Prove2me | Theorems.hex_97.hex_8e.Thm_P2M_GlobalTheory_SwapShearLines_incV_sub__6bd2bd1fd15f
-- name    : P2M_GlobalTheory_SwapShearLines_incV_sub__6bd2bd1fd15f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:32:04.511417+00:00
-- url     : https://prove2.me/theorems/978e1d25-2320-52f0-b654-c6258a4ff505
-- title:
--   P2 M Global Theory Swap Shear Lines inc V sub  6bd2bd1fd15f: P2 M Global Theory Swap Shear Lines inc V sub  6bd2bd1fd15f
-- statement:
--   The P2 M Global Theory Swap Shear Lines inc V sub  6bd2bd1fd15f construction uses the P2 M Global Theory Swap Shear Lines inc V sub  6bd2bd1fd15f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReconfiguredTripleCompatibility.lean#L193-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReconfiguredTripleCompatibility.lean#L193-L194

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_05.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReconfiguredTripleCompatibility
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
open GlobalTheory GlobalTheory.SwapShearLines
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_SwapShearLines_incV_sub__6bd2bd1fd15f {n : ℕ} (a b : Fin n → E) : incV F (a - b) = incV F a - incV F b := by sorry

alias «GlobalTheory».«SwapShearLines».«incV_sub'» := P2M_GlobalTheory_SwapShearLines_incV_sub__6bd2bd1fd15f
