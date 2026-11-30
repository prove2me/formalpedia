-- Prove2me | Theorems.hex_b8.hex_62.Thm_MassDataIdxK_ratV_zsmul
-- name    : MassDataIdxK.ratV_zsmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:53:01.331336+00:00
-- url     : https://prove2.me/theorems/b8621fca-595c-5b9d-83b4-46306f552bc5
-- title:
--   Mass Data Idx K: rat V zsmul
-- statement:
--   The Mass Data Idx K construction uses the rat V zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/T2SpaceScalarTensorExt.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/T2SpaceScalarTensorExt.lean#L33-L35

import Mathlib
import Definitions.hex_2a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_TensTopRing
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_53.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_T2SpaceScalarTensorExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxK
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain Topology
open scoped Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F))

theorem MassDataIdxK.ratV_zsmul (m : ℤ) (x : Fin n → E) :
    ratV (F := F) (Fv F v) (m • x) = m • ratV (F := F) (Fv F v) x := by sorry
