-- Prove2me | Theorems.hex_71.hex_b9.Thm_UpperTheory_GalS_card_rootsBar
-- name    : UpperTheory.GalS.card_rootsBar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:35:32.547349+00:00
-- url     : https://prove2.me/theorems/71b91c0e-33dd-528f-ad1f-d8e29462d63f
-- title:
--   Gal S: card roots Bar
-- statement:
--   The Gal S construction uses the card roots Bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/CardRootsBar.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/CardRootsBar.lean#L64-L66

import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_b4.hex_3e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzBigDef
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueCoprimeConjugation
import Definitions.hex_a4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdmissibleBranchingIffIsBranching
import Definitions.hex_80.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeLocalGlobal
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeParameterSquarefree
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_1e.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_CardRootsBar
import Theorems.hex_77.hex_53.Thm_GlobalTheory_Compare_TeichmullerRoots_card_rootsBar
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_6b.hex_17.Thm_GlobalTheory_TameLabels_card_rootsBar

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

theorem UpperTheory.GalS.card_rootsBar {p : ℕ} [Fact p.Prime] (a : (ZMod p)[X]) : Multiset.card (Formalism.CyclotomicNorms.rootsBar a) = a.natDegree := by sorry
