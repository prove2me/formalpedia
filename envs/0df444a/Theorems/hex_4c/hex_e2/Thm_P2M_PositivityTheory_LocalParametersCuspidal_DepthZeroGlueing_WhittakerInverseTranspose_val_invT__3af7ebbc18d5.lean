-- Prove2me | Theorems.hex_4c.hex_e2.Thm_P2M_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_WhittakerInverseTranspose_val_invT__3af7ebbc18d5
-- name    : P2M_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_WhittakerInverseTranspose_val_invT__3af7ebbc18d5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:14:07.094871+00:00
-- url     : https://prove2.me/theorems/4ce2b437-1ca1-5370-897f-f9ae6af09eae
-- title:
--   P2 M Positivity Theory Local Parameters Cuspidal Depth Zero Glueing Whittaker Inverse Transpose val inv T  3af7ebbc18d5: P2 M Positivity Theory Local Parameters Cuspidal Depth Zero Glueing Whittaker I
-- statement:
--   The P2 M Positivity Theory Local Parameters Cuspidal Depth Zero Glueing Whittaker Inverse Transpose val inv T  3af7ebbc18d5 construction uses the P2 M Positivity Theory Local Parameters Cuspidal Depth Zero Glueing Whittaker Inverse Transpose val inv T  3af7ebbc18d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/WhittakerSupportTildeOf.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/WhittakerSupportTildeOf.lean#L27-L29

import Mathlib
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_1c.hex_6c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsLevelOne
import Definitions.hex_62.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_SuperDiagUSingle
import Definitions.hex_41.hex_d5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_WhittakerSupportTildeOf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Whittaker
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.LocalParametersCuspidal PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option linter.unusedSectionVars false
open PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.WhittakerInverseTranspose

theorem P2M_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_WhittakerInverseTranspose_val_invT__3af7ebbc18d5 {R : Type} [CommRing R] (n : ℕ) (g : GL (Fin n) R) :
    ((GlobalTheory.CuspRep.invT n R g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀ := by sorry

alias «PositivityTheory».«LocalParametersCuspidal».«DepthZeroGlueing».«WhittakerInverseTranspose».«val_invT'» := P2M_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_WhittakerInverseTranspose_val_invT__3af7ebbc18d5
