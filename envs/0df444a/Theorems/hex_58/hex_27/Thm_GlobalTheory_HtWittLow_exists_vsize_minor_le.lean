-- Prove2me | Theorems.hex_58.hex_27.Thm_GlobalTheory_HtWittLow_exists_vsize_minor_le
-- name    : GlobalTheory.HtWittLow.exists_vsize_minor_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T22:01:11.293083+00:00
-- url     : https://prove2.me/theorems/58271ef1-cfd4-5974-ab86-667a10bc4645
-- title:
--   Ht Witt Low: exists vsize minor le
-- statement:
--   The Ht Witt Low construction uses the exists vsize minor le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo.lean#L222-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo.lean#L222-L235

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittAnisotropicGroupNormalizesFlagUnipotent
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_57.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightLeOfNoShortVectorStatement
import Definitions.hex_4e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeighStatement
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_77.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtWittLow
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.UG IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.AdelicU GlobalTheory.HtOrth Filter
open scoped TensorProduct NNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m k ρ : ℕ} (g : GL (Fin m) (AE D)) (e : Mx D m ρ) (i₀ : Mx D m k) (x : Fin k → AE D) (r : Fin ρ ⊕ Unit → Fin m)

theorem GlobalTheory.HtWittLow.exists_vsize_minor_le : ∃ C : ℝ, ∀ (g : GL (Fin m) (AE D)) (x : Fin k → AE D) (r : Fin ρ ⊕ Unit → Fin m) (z : AE D),
    IsUnit z → z = ((g.1 ⬝ fromCols e (replicateCol Unit (i₀ *ᵥ x))).submatrix r id).det → ∀ l : ℕ, 0 < l →
      vsize (fun _ : Fin l => z) ≤ C * (heightGL D.host.F g : ℝ) ^ (ρ + 1) * vsize x := by sorry
