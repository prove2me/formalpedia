-- Prove2me | Theorems.hex_b7.hex_e0.Thm_GlobalTheory_ThKSumm_exists_leftInverse
-- name    : GlobalTheory.ThKSumm.exists_leftInverse
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T15:25:00.859563+00:00
-- url     : https://prove2.me/theorems/b7e0c7d1-1539-577d-a786-4642930e57ad
-- title:
--   Th KSumm: exists left Inverse
-- statement:
--   The Th KSumm construction uses the exists left Inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenIntertwinerDoubleRestrictionPair.lean#L53-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenIntertwinerDoubleRestrictionPair.lean#L53-L74

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerDoubleRestrictionStatement
import Definitions.hex_94.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestrictionCharacterStatement
import Definitions.hex_9a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentQuotientUnitVolumeStatement
import Definitions.hex_c8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerDoubleRestrictionPair
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_74.hex_5b.Thm_GlobalTheory_PosOneData_exists_leftInverse
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.ThKSumm

theorem GlobalTheory.ThKSumm.exists_leftInverse {E : Type} [Field E] {d d₁ : ℕ} (x y : Fin d → E) (ι : Matrix (Fin d) (Fin d₁) E)
    (hrank : d = d₁ + 2)
    (hspan : ⊤ ≤ Submodule.span E (Set.range ![x, y]) ⊔ LinearMap.range (Matrix.mulVecLin ι)) :
    ∃ Lm : Matrix (Fin d₁) (Fin d) E, Lm * ι = 1 := by sorry
