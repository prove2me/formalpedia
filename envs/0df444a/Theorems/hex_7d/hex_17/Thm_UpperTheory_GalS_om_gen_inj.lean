-- Prove2me | Theorems.hex_7d.hex_17.Thm_UpperTheory_GalS_om_gen_inj
-- name    : UpperTheory.GalS.om_gen_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:37:03.631686+00:00
-- url     : https://prove2.me/theorems/7d17f205-823c-5905-b0b3-d63b7c032bc3
-- title:
--   Gal S: om gen inj
-- statement:
--   The Gal S construction uses the om gen inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/CardRootsBar.lean#L15-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/CardRootsBar.lean#L15-L47

import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_b4.hex_3e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzBigDef
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueCoprimeConjugation
import Definitions.hex_a4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdmissibleBranchingIffIsBranching
import Definitions.hex_80.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeLocalGlobal
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeParameterSquarefree
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_1e.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_CardRootsBar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open UpperTheory UpperTheory.GalS

theorem UpperTheory.GalS.om_gen_inj {D : D7} (P : PairedCharacterCondition.Pend D) (k : Fin 2) (w : PlE D.host) (hw : w ∈ placesOver D.host.E (D.host.g k))
    {γ : GE D.nd} (hγ : TameGenAt (D.nd.plOm.1 w) γ) {x y : Fb (D.host.g k) (D.host.g_prime k)} (hx : x ≠ 0) (hy : y ≠ 0)
    (e : P.om k w x γ = P.om k w y γ) : x = y := by sorry
