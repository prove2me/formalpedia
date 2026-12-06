-- Prove2me | Theorems.hex_73.hex_5e.Thm_GlobalTheory_FinInclSmall_finIncl_small
-- name    : GlobalTheory.FinInclSmall.finIncl_small
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:23:56.288741+00:00
-- url     : https://prove2.me/theorems/735ec95e-d0f8-51a6-89ee-8a89c3653b67
-- title:
--   Fin Incl Small: fin Incl small
-- statement:
--   The Fin Incl Small construction uses the fin Incl small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleIntegersScaleSmall.lean#L77-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleIntegersScaleSmall.lean#L77-L114

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_f0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchPartFinIncl
import Definitions.hex_e3.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FundamentalEquivalence_FundamentalContinuity_AdelicIsomorphismStatement
import Definitions.hex_fc.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleIntegersScaleSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FinInclSmall

theorem GlobalTheory.FinInclSmall.finIncl_small : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
    ∀ U ∈ nhds (0 : AE F E), ∃ N : ℕ, 1 ≤ N ∧ ∀ y ∈ Formalism.MainNotions.S.IntAf F E,
      GlobalTheory.ArchFinSplit.finIncl F E ((N : E ⊗[F] FiniteAdeleRing (𝓞 F) F) * y) ∈ U := by sorry
