-- Prove2me | Theorems.hex_8f.hex_a8.Thm_GlobalTheory_LeviIndep_relation_pair
-- name    : GlobalTheory.LeviIndep.relation_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:24:11.548581+00:00
-- url     : https://prove2.me/theorems/8fa83334-75aa-5f33-8891-9eef73a37b3c
-- title:
--   Levi Indep: relation pair
-- statement:
--   The Levi Indep construction uses the relation pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicComplementFormRestrict.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicComplementFormRestrict.lean#L54-L62

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_d3.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementFormRestrict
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

theorem GlobalTheory.LeviIndep.relation_pair (σ : E →ₐ[F] E) {n n₁ : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (x y : Fin n → E) (ι : Matrix (Fin n) (Fin n₁) E) (a b : AE F E) (w : Fin n₁ → AE F E)
    (h : a • incV F x + incM F ι *ᵥ w + b • incV F y = 0) (z : Fin n → E) :
    a * inclR (F := F) (AF F) (form σ J x z) +
      ∑ k : Fin n₁, (w k * inclR (F := F) (AF F) (form σ J (fun i => ι i k) z) : AE F E) +
      b * inclR (F := F) (AF F) (form σ J y z) = 0 := by sorry
