-- Prove2me | Theorems.hex_ac.hex_bf.Thm_GlobalTheory_LeviCols_form_entry
-- name    : GlobalTheory.LeviCols.form_entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:54:25.869482+00:00
-- url     : https://prove2.me/theorems/acbfe383-8be3-5c08-9153-37d6d2e246c9
-- title:
--   Levi Cols: form entry
-- statement:
--   The Levi Cols construction uses the form entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicComplementNondegenerate.lean#L89-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicComplementNondegenerate.lean#L89-L96

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_ec.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementNondegenerate
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.LeviCols

theorem GlobalTheory.LeviCols.form_entry {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n m l : ℕ}
    (J : Matrix (Fin n) (Fin n) E) (A : Matrix (Fin n) (Fin m) E) (B : Matrix (Fin n) (Fin l) E) (k : Fin m) (l' : Fin l) :
    (Aᵀ * J * B.map σ) k l' = form σ J (fun i => A i k) (fun i => B i l') := by sorry
