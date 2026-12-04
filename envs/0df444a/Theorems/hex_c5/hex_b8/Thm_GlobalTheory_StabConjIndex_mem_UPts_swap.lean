-- Prove2me | Theorems.hex_c5.hex_b8.Thm_GlobalTheory_StabConjIndex_mem_UPts_swap
-- name    : GlobalTheory.StabConjIndex.mem_UPts_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:16:39.248927+00:00
-- url     : https://prove2.me/theorems/c5b87865-db13-50fb-a04f-ddb1756c43e3
-- title:
--   Stab Conj Index: mem UPts swap
-- statement:
--   The Stab Conj Index construction uses the mem UPts swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelIndexConjLevelVL.lean#L136-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelIndexConjLevelVL.lean#L136-L152

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_7c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHeckeOpFullDualLab
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_a8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexMulMeasure
import Definitions.hex_6d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexConjLevelVL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open MeasureTheory
open GlobalTheory GlobalTheory.StabConjIndex
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
omit [NumberField E]

theorem GlobalTheory.StabConjIndex.mem_UPts_swap (g : GL (Fin n) (v.adicCompletion F ⊗[F] E)) :
    bc (swap (E := E) v).toRingHom g ∈ UPts σ J (v.adicCompletion F) ↔ g ∈ Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.HR (v.adicCompletion F) σ J := by sorry
