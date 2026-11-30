-- Prove2me | Theorems.hex_8a.hex_e6.Thm_Formalism_HermiteSiegelSlopes_baseChangeMap_linearIndependent
-- name    : Formalism.HermiteSiegelSlopes.baseChangeMap_linearIndependent
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:35:22.367594+00:00
-- url     : https://prove2.me/theorems/8ae60c7c-745c-47d3-978f-e07fbe5888b7
-- title:
--   Hermite Siegel Slopes: base Change Map linear Independent
-- statement:
--   The Hermite Siegel Slopes construction uses the base Change Map linear Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MonomialMeanResidues/MonomialMeanProofs/SpanEqTopAndRankOfLinearIndependent.lean#L557-L559
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MonomialMeanResidues/MonomialMeanProofs/SpanEqTopAndRankOfLinearIndependent.lean#L557-L559

import Definitions.hex_74.hex_d4.Def_Formalism_MonomialMeanResidues_FilteredDegree
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_3a.hex_1f.Def_Formalism_MonomialMeanResidues_MonomialMeanProofs_SpanEqTopAndRankOfLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Finset
noncomputable section
open Formalism Formalism.HermiteSiegelSlopes
open Formalism.HN
open scoped nonZeroDivisors
open IsDedekindDomain
variable {F E ι : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Fintype ι] [DecidableEq ι]

theorem Formalism.HermiteSiegelSlopes.baseChangeMap_linearIndependent {j : ℕ} (e : Fin j → ι → F) (he : LinearIndependent F e) :
    LinearIndependent E (fun a => bcMap (E := E) (e a)) := by sorry
