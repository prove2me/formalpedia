-- Prove2me | Theorems.hex_7d.hex_ae.Thm_GlobalTheory_NormOneChar_tame_pow_eq_one
-- name    : GlobalTheory.NormOneChar.tame_pow_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:58:23.433062+00:00
-- url     : https://prove2.me/theorems/7daedbab-491d-59f9-a401-52e40992d0ad
-- title:
--   Norm One Char: tame pow eq one
-- statement:
--   The Norm One Char construction uses the tame pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PowMemRatOneSupCongOne.lean#L116-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PowMemRatOneSupCongOne.lean#L116-L134

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_NormComparisonConstants
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Definitions.hex_43.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowMemRatOneSupCongOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormOneChar
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Theta GlobalTheory.FinalJoin
open scoped TensorProduct

theorem GlobalTheory.NormOneChar.tame_pow_eq_one : ∀ (D : D7) (N : ℕ) (xi : (AfE D)ˣ →* ℂˣ), 0 < N → (∀ (x : (AfE D)ˣ) (a : D.host.E), (x : AfE D) = 1 ⊗ₜ a → NormOne x → xi x = 1) → (∀ x, NormOne x → CongOne N x → xi x = 1) → ∀ x, NormOne x → xi x ^ (2 * classNumber D.host.E * Nat.card (𝓞 D.host.E ⧸ Ideal.span {(N : 𝓞 D.host.E)})ˣ) = 1 := by sorry
