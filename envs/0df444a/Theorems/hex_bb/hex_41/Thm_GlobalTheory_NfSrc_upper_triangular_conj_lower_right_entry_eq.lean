-- Prove2me | Theorems.hex_bb.hex_41.Thm_GlobalTheory_NfSrc_upper_triangular_conj_lower_right_entry_eq
-- name    : GlobalTheory.NfSrc.upper_triangular_conj_lower_right_entry_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:59:42.636128+00:00
-- url     : https://prove2.me/theorems/bb416bd2-de89-530a-b5c6-f287ddda4720
-- title:
--   Nf Src: upper triangular conj lower right entry eq
-- statement:
--   The Nf Src construction uses the upper triangular conj lower right entry eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsOrdinaryNormalFormUnramifiedSource.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsOrdinaryNormalFormUnramifiedSource.lean#L23-L32

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_99.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_VanishOrdL
import Definitions.hex_5b.hex_ba.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ZetaUr
import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_be.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_RepNewform
import Definitions.hex_e1.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoefficientRingFiniteExtensionPadicStatement
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImportsExtra
import Definitions.hex_f8.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUpperTriangularConjIntegralCompactStatement
import Definitions.hex_18.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedOfLevelAwayInertiaCharactersStatement
import Definitions.hex_53.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterPowPredEqOneOfKillsPrimeRootsStatement
import Definitions.hex_c2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IrreducibleRestrictionOfIsoStatement
import Definitions.hex_9d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNf
import Definitions.hex_06.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SrcOfRepIso
import Definitions.hex_c6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOrdinaryNormalFormUnramifiedSource
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.NfSrc

theorem GlobalTheory.NfSrc.upper_triangular_conj_lower_right_entry_eq {k : Type} [Field k] (B : GL (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k)
    (hB : (B : Matrix (Fin 2) (Fin 2) k) 1 0 = 0) (hX : X 1 0 = 0) :
    ((B : Matrix (Fin 2) (Fin 2) k) * X * ((B⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)) 1 1 = X 1 1 := by sorry
