-- Prove2me | Theorems.hex_d5.hex_59.Thm_UpperTheory_Esk_EllipticTermsContribution_det_r
-- name    : UpperTheory.Esk.EllipticTermsContribution.det_r
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:04:04.212815+00:00
-- url     : https://prove2.me/theorems/d5594abe-3d1b-48b8-a4f2-23c6899f3f8d
-- title:
--   Elliptic Terms Contribution: det r
-- statement:
--   The Elliptic Terms Contribution construction uses the det r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/EllipticTermsContributionProof.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/EllipticTermsContributionProof.lean#L77-L79

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_4f.hex_eb.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_EllipticTermsContributionProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.EllipticTermsContribution
open UpperTheory.Esk

theorem UpperTheory.Esk.EllipticTermsContribution.det_r {F I Gf : Type} [Field F] [Group Gf] (D : Dat F I Gf) (v : I) (g : GL (Fin 2) F) :
    (D.r v g).val.det = D.σ v g.val.det := by sorry
