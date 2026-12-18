-- Prove2me | Theorems.hex_92.hex_07.Thm_UpperTheory_CBC_SatakeConjugationGLMap_hasSat_conj
-- name    : UpperTheory.CBC.SatakeConjugationGLMap.hasSat_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:42:45.514846+00:00
-- url     : https://prove2.me/theorems/92076504-626a-5e3c-819a-50c24b69375e
-- title:
--   Satake Conjugation GLMap: has Sat conj
-- statement:
--   The Satake Conjugation GLMap construction uses the has Sat conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSatR.lean#L236-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSatR.lean#L236-L247

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalComponentsThetaPull
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_b1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorEqProductAbove
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_2b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivOfIsSubquotient
import Definitions.hex_4f.hex_dc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSConjSatR
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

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
variable {M : Type} [Field M] [NumberField M] [IsTotallyReal M] {n : ℕ}

theorem UpperTheory.CBC.SatakeConjugationGLMap.hasSat_conj (c : M ≃+* M) (s : Ad M ≃+* Ad M) (hs : ∀ x, (s x).2 = conjFin c x.2)
    {P P' : UpperTheory.V.TR.CuspSub M n} (h : Rel s P P') (v : HeightOneSpectrum (𝓞 M)) (B : Multiset ℂˣ)
    (hB : P.HasSat v B) : P'.HasSat (conjSrc c v) B := by sorry
