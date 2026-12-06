-- Prove2me | Theorems.hex_8d.hex_b8.Thm_GlobalTheory_ThetaCplV_exists_isOpen_isCompact_finU
-- name    : GlobalTheory.ThetaCplV.exists_isOpen_isCompact_finU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:38:50.602726+00:00
-- url     : https://prove2.me/theorems/8db8e3b1-eda5-5bac-a209-e48583a3b2b0
-- title:
--   Theta Cpl V: exists is Open is Compact fin U
-- statement:
--   The Theta Cpl V construction uses the exists is Open is Compact fin U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenSubgroupCompactInterFinite.lean#L193-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenSubgroupCompactInterFinite.lean#L193-L277

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_a7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCompactPreimage
import Definitions.hex_09.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupCompactInterFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaCplV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThetaCplV.exists_isOpen_isCompact_finU : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsCMExt F E σ →
    ∃ U : Subgroup (UA σ J), IsOpen (U : Set (UA σ J)) ∧
      IsCompact ((U ⊓ finU σ J : Subgroup (UA σ J)) : Set (UA σ J)) := by sorry
