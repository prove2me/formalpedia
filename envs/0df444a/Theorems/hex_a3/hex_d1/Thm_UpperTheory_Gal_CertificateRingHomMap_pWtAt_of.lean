-- Prove2me | Theorems.hex_a3.hex_d1.Thm_UpperTheory_Gal_CertificateRingHomMap_pWtAt_of
-- name    : UpperTheory.Gal.CertificateRingHomMap.pWtAt_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:20:58.972417+00:00
-- url     : https://prove2.me/theorems/a3d19292-a579-5440-b405-b51e195909bd
-- title:
--   Certificate Ring Hom Map: p Wt At of
-- statement:
--   The Certificate Ring Hom Map construction uses the p Wt At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/PWtAtOf.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/PWtAtOf.lean#L9-L18

import Mathlib
import Definitions.hex_3f.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CharConj
import Definitions.hex_2e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePartAtOwnWeightNeBot
import Definitions.hex_f2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueWeightDefiniteUnitaryAt
import Definitions.hex_62.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAutomorphicOfWeightOfNonzeroFixedFinPartForm
import Definitions.hex_47.hex_f1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PWtAtOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions UpperTheory.Gal.CertificateRingHomMap
open scoped Classical

theorem UpperTheory.Gal.CertificateRingHomMap.pWtAt_of :
    UpperTheory.Gal.CertificateRingHomMap.WtAt := by sorry
