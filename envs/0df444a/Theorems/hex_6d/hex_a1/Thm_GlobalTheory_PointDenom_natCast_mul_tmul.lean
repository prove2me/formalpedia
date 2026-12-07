-- Prove2me | Theorems.hex_6d.hex_a1.Thm_GlobalTheory_PointDenom_natCast_mul_tmul
-- name    : GlobalTheory.PointDenom.natCast_mul_tmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:11:02.725309+00:00
-- url     : https://prove2.me/theorems/6da152b9-37bb-512e-994e-35f24d0f815f
-- title:
--   Point Denom: nat Cast mul tmul
-- statement:
--   The Point Denom construction uses the nat Cast mul tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFinitePartDenominatorLeHeightPow.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFinitePartDenominatorLeHeightPow.lean#L31-L34

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFinNormComparison
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_67.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinitePartDenominatorLeHeightPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PointDenom
open GlobalTheory.HolDict.ShortVec (intRing)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F

theorem GlobalTheory.PointDenom.natCast_mul_tmul (c e : ℕ) (x : E) (a : 𝔸) :
    ((c * e : ℕ) : E ⊗[F] 𝔸) * (x ⊗ₜ[F] a) = ((c : E) * x) ⊗ₜ[F] ((e : 𝔸) * a) := by sorry
