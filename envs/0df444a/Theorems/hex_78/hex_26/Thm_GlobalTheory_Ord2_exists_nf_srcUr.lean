-- Prove2me | Theorems.hex_78.hex_26.Thm_GlobalTheory_Ord2_exists_nf_srcUr
-- name    : GlobalTheory.Ord2.exists_nf_srcUr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:55:06.776931+00:00
-- url     : https://prove2.me/theorems/7826a73c-f4e4-594b-be4d-ccdb9347b119
-- title:
--   Ord2: exists nf src Ur
-- statement:
--   The Ord2 construction uses the exists nf src Ur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsOrdinaryNormalFormUnramifiedSource.lean#L36-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsOrdinaryNormalFormUnramifiedSource.lean#L36-L139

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

theorem GlobalTheory.Ord2.exists_nf_srcUr : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ι : Qbar l ≃+* ℂ) (e : ℕ) (W : R2 Ω l), l ≠ 2 → 1 ≤ e → admitted ι e W → SrcL ι e W → ∃ (S : Finset Pl) (A : ValuationSubring Ω) (W' : R2 Ω l) (g : Newform (2 * e + 1)), RepIso W W' ∧ Nf e S A W' ∧ SrcUr ι e A W' g := by sorry
