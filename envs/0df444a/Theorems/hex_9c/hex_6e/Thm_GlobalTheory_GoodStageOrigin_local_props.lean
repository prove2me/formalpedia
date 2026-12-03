-- Prove2me | Theorems.hex_9c.hex_6e.Thm_GlobalTheory_GoodStageOrigin_local_props
-- name    : GlobalTheory.GoodStageOrigin.local_props
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T01:31:27.708872+00:00
-- url     : https://prove2.me/theorems/9c6e1293-63f3-56c4-b726-f5d090301d98
-- title:
--   Good Stage Origin: local props
-- statement:
--   The Good Stage Origin construction uses the local props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorsOfConstantsFlatNormalStageAtOrigin.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorsOfConstantsFlatNormalStageAtOrigin.lean#L15-L36

import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeIsDomainIsIntegrallyClos
import Definitions.hex_11.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictHenselisationEtaleOverPolynomial
import Definitions.hex_33.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHomToStrictlyHenselianNormalStatement
import Definitions.hex_e8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdealExtensionPrime
import Definitions.hex_0f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalStageTensorPolynomialOriginStatement
import Definitions.hex_de.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorsOfConstantsFlatNormalStageAtOrigin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
noncomputable section
open GlobalTheory GlobalTheory.GoodStageOrigin

theorem GlobalTheory.GoodStageOrigin.local_props (A' : Type) [CommRing A'] [IsDomain A'] [IsNoetherianRing A'] [IsIntegrallyClosed A']
    (E : Type) [CommRing E] [Algebra (Polynomial A') E] [Algebra.Etale (Polynomial A') E]
    (Q : Ideal E) [Q.IsPrime] :
    IsDomain (Localization.AtPrime Q) ∧ IsNoetherianRing (Localization.AtPrime Q) ∧
      IsIntegrallyClosed (Localization.AtPrime Q) ∧
      (letI : Algebra A' (Localization.AtPrime Q) :=
        ((algebraMap (Polynomial A') (Localization.AtPrime Q)).comp Polynomial.C).toAlgebra
       Module.Flat A' (Localization.AtPrime Q)) := by sorry
