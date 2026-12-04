-- Prove2me | Theorems.hex_b6.hex_0e.Thm_GlobalTheory_DefiniteBCFrozen_baseChangeDefinite_of_cmDatum_recLaws
-- name    : GlobalTheory.DefiniteBCFrozen.baseChangeDefinite_of_cmDatum_recLaws
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:42:23.316152+00:00
-- url     : https://prove2.me/theorems/b60e937d-5543-5def-8043-5047676007b0
-- title:
--   Definite BCFrozen: base Change Definite of cm Datum rec Laws
-- statement:
--   The Definite BCFrozen construction uses the base Change Definite of cm Datum rec Laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BaseChangeDefiniteOfCmDatumRecLaws.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BaseChangeDefiniteOfCmDatumRecLaws.lean#L25-L30

import Mathlib
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeDefiniteOfCmDatumRecLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.DefiniteBC
open GlobalTheory GlobalTheory.DefiniteBCFrozen
attribute [local instance] GlobalTheory.CuspRep.host_isCMField

theorem GlobalTheory.DefiniteBCFrozen.baseChangeDefinite_of_cmDatum_recLaws : ∀ (D : D7) (rc : RecMap D.naut), GlobalTheory.Published.BaseChangeDefiniteUnitary →
    GlobalTheory.Published.BernsteinUnitaryProductIrreducible → DiscreteSpectrum D.host.E → RecProd rc → RecSpeh rc →
    RecSatake rc → CuspRead rc → UnitaryRead D.nbc rc → SphericalInertData.Conclusion1 D := by sorry
