-- Prove2me | Theorems.hex_73.hex_60.Thm_Formalism_InvariantFactorPaths_G7_WModel_frob_sub_pow
-- name    : Formalism.InvariantFactorPaths.G7.WModel.frob_sub_pow
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T03:56:09.561848+00:00
-- url     : https://prove2.me/theorems/736009c9-23d8-4549-980a-40ec22959749
-- title:
--   WModel: frob sub pow
-- statement:
--   The WModel construction uses the frob sub pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/WModel.lean#L133-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/WModel.lean#L133-L140

import Mathlib
import Definitions.hex_90.hex_4a.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementW
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_95.hex_cd.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_WModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7
open Formalism.InvariantFactorPaths.G7.WModel
variable (p : ℕ) [hp : Fact p.Prime]

theorem Formalism.InvariantFactorPaths.G7.WModel.frob_sub_pow (w : WW p) : ∃ y : WW p, WittVector.frobenius w - w ^ p = (p : WW p) * y := by sorry
