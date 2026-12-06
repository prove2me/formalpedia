-- Prove2me | Theorems.hex_bb.hex_33.Thm_GlobalTheory_LevGChar_gU_mul
-- name    : GlobalTheory.LevGChar.gU_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:38:14.709591+00:00
-- url     : https://prove2.me/theorems/bb33e107-7e52-5377-ab13-2ba4dbbc97b8
-- title:
--   Lev GChar: g U mul
-- statement:
--   The Lev GChar construction uses the g U mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelGroupWithCharacterAtTypePlaces.lean#L591-L624
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelGroupWithCharacterAtTypePlaces.lean#L591-L624

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_2e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupWithCharacterAtTypePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevGChar
variable (D : D7) (T : TwR D.LL0 D.nd)
variable (θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (↥D.LL0)ˣ)
variable (i : T.Tw) (k : ℕ) (b : Bool) (kv : Σ kk : Fin 2, D.nd.PlG kk) (s : SplitPlace D.host.E)
    (red : s.v.adicCompletionIntegers (maximalRealSubfield D.host.E) →+* ZMod (D.host.g kv.1))
    (τ : (ZMod (D.host.g kv.1))ˣ →* (FractionRing (T.O i))ˣ)
open Classical

theorem GlobalTheory.LevGChar.gU_mul
    (hred : ∀ z : s.v.adicCompletionIntegers (maximalRealSubfield D.host.E),
      Valued.v (z : s.v.adicCompletion (maximalRealSubfield D.host.E)) < 1 → red z = 0)
    (x y : Matrix (Fin D.R.nV) (Fin D.R.nV) (s.v.adicCompletion (maximalRealSubfield D.host.E)))
    (hx : NX.InLevG s.v D.R.r x) (hy : NX.InLevG s.v D.R.r y)
    (hdx : Valued.v (NX.detT D.R.r x) = 1) (hdy : Valued.v (NX.detT D.R.r y) = 1) :
    gU D T θ i k b kv s red τ (x * y) = gU D T θ i k b kv s red τ x * gU D T θ i k b kv s red τ y := by sorry
