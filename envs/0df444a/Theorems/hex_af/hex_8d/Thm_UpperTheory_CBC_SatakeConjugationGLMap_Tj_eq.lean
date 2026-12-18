-- Prove2me | Theorems.hex_af.hex_8d.Thm_UpperTheory_CBC_SatakeConjugationGLMap_Tj_eq
-- name    : UpperTheory.CBC.SatakeConjugationGLMap.Tj_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:07:45.529074+00:00
-- url     : https://prove2.me/theorems/af8dba05-04eb-5321-b84f-d9557f9750b9
-- title:
--   Satake Conjugation GLMap: Tj eq
-- statement:
--   The Satake Conjugation GLMap construction uses the Tj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSatR.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSatR.lean#L36-L37

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalComponentsThetaPull
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_b1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorEqProductAbove
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_2b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivOfIsSubquotient
import Definitions.hex_4f.hex_dc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSConjSatR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open UpperTheory UpperTheory.CBC UpperTheory.CBC.SatakeConjugationGLMap
variable {n : ℕ}

theorem UpperTheory.CBC.SatakeConjugationGLMap.Tj_eq {L : Type} [Field L] (O : Subring L) (ϖ : L) (j : ℕ) :
    Formalism.UG.Tj ℂ n O ϖ j = Set.indicator {g | InS O ϖ j g} 1 := by sorry
