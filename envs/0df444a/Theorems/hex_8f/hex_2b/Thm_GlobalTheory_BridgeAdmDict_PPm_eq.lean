-- Prove2me | Theorems.hex_8f.hex_2b.Thm_GlobalTheory_BridgeAdmDict_PPm_eq
-- name    : GlobalTheory.BridgeAdmDict.PPm_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:34:08.265494+00:00
-- url     : https://prove2.me/theorems/8f2b96d2-abdd-50e7-82e1-301efef34b3d
-- title:
--   Bridge Adm Dict: PPm eq
-- statement:
--   The Bridge Adm Dict construction uses the PPm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleDictionaryOfParams.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleDictionaryOfParams.lean#L19-L22

import Mathlib
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_fa.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicCharacterOfAdmStatement
import Definitions.hex_e3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsDictionaryAtEmbeddingOverRealPlaceStatement
import Definitions.hex_4f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleDictionaryOfParams
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
open GlobalTheory GlobalTheory.BridgeAdmDict

theorem GlobalTheory.BridgeAdmDict.PPm_eq (D : D7) (i : D.nd.Loc) (ρ : D.what₂.Tau) :
    AdmissibleParameterJ.PPm D (D.nd.j i) ρ = GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary.PP D i ρ := by sorry
