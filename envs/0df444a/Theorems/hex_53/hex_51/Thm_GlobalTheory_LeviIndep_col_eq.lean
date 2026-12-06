-- Prove2me | Theorems.hex_53.hex_51.Thm_GlobalTheory_LeviIndep_col_eq
-- name    : GlobalTheory.LeviIndep.col_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:23:01.575497+00:00
-- url     : https://prove2.me/theorems/53513590-45a1-5511-91f9-0fd8fda6af39
-- title:
--   Levi Indep: col eq
-- statement:
--   The Levi Indep construction uses the col eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicComplementFormRestrict.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicComplementFormRestrict.lean#L64-L66

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_d3.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementFormRestrict
import Theorems.hex_7c.hex_54.Thm_Formalism_L2_DIV_KerChain_col_eq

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
open GlobalTheory GlobalTheory.LeviIndep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LeviIndep.col_eq {n n₁ : ℕ} (ι : Matrix (Fin n) (Fin n₁) E) (k : Fin n₁) :
    ι *ᵥ Pi.single k 1 = fun i => ι i k := by sorry
