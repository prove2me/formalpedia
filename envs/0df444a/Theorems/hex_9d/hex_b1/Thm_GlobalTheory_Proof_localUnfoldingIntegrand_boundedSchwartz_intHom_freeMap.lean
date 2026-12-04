-- Prove2me | Theorems.hex_9d.hex_b1.Thm_GlobalTheory_Proof_localUnfoldingIntegrand_boundedSchwartz_intHom_freeMap
-- name    : GlobalTheory.Proof.localUnfoldingIntegrand_boundedSchwartz.intHom_freeMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:47:27.756251+00:00
-- url     : https://prove2.me/theorems/9db18e32-8cc7-5cc9-bd58-e62e727f3496
-- title:
--   local Unfolding Integrand bounded Schwartz: int Hom free Map
-- statement:
--   The local Unfolding Integrand bounded Schwartz construction uses the int Hom free Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocalUnfoldingIntegrandBoundedSchwartz.lean#L84-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocalUnfoldingIntegrandBoundedSchwartz.lean#L84-L92

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_e7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnfoldingIntegrandBoundedSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.QNormal
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.localUnfoldingIntegrand_boundedSchwartz
variable {E : Type} [Field E] {n' c' n c : ℕ}
variable [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
open NumberField IsDedekindDomain
variable {E : Type} [Field E] {n' c' n c : ℕ}
variable [NumberField E] {P : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.Proof.localUnfoldingIntegrand_boundedSchwartz.intHom_freeMap {u : _root_.Formalism.L2.Col.Loc.FC n' c' n c → E}
    (hu : ∀ i, _root_.Formalism.L2.Col.IntAt P (u i)) : _root_.GlobalTheory.QNormal.IntHom P (_root_.GlobalTheory.Proof.localUnfoldingIntegrand_boundedSchwartz.freeMap u) := by sorry
