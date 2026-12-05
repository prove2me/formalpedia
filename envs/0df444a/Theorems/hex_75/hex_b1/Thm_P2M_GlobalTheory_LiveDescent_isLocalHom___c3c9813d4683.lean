-- Prove2me | Theorems.hex_75.hex_b1.Thm_P2M_GlobalTheory_LiveDescent_isLocalHom___c3c9813d4683
-- name    : P2M_GlobalTheory_LiveDescent_isLocalHom___c3c9813d4683
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:55:23.279419+00:00
-- url     : https://prove2.me/theorems/75b121f3-2e0b-544b-9d8e-3b512234de94
-- title:
--   P2 M Global Theory Live Descent is Local Hom   c3c9813d4683: P2 M Global Theory Live Descent is Local Hom   c3c9813d4683
-- statement:
--   The P2 M Global Theory Live Descent is Local Hom   c3c9813d4683 construction uses the P2 M Global Theory Live Descent is Local Hom   c3c9813d4683 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IrreducibleResidualPointDescendsCoefficientExten.lean#L122-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IrreducibleResidualPointDescendsCoefficientExten.lean#L122-L127

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc
import Definitions.hex_15.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompositionSetting
import Definitions.hex_8c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IrreducibleResidualPointDescendsCoefficientExten
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
open GlobalTheory GlobalTheory.LiveDescent
open GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.AbsoluteIrreducibilityOfTraceSpan
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
variable {N₀ N₁ : NData R H what₂} {A₀ : NAut N₀} {A₁ : NAut N₁} {i₀ : N₀.Loc} {i₁ : N₁.Loc}

theorem P2M_GlobalTheory_LiveDescent_isLocalHom___c3c9813d4683 (a : LocExt N₀ N₁ A₀ A₁ i₀ i₁) : IsLocalHom a.φ := by sorry

alias «GlobalTheory».«LiveDescent».«isLocalHom_φ» := P2M_GlobalTheory_LiveDescent_isLocalHom___c3c9813d4683
