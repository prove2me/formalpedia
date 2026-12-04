-- Prove2me | Theorems.hex_bb.hex_53.Thm_GlobalTheory_SplitFlag_flagChain_step_hi
-- name    : GlobalTheory.SplitFlag.flagChain_step_hi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:25:06.362483+00:00
-- url     : https://prove2.me/theorems/bb538bb6-75f0-5a2f-a88b-8eab5cdc20bb
-- title:
--   Split Flag: flag Chain step hi
-- statement:
--   The Split Flag construction uses the flag Chain step hi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemIsotropicFlagUnipotentIffSplitChainTrivial.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemIsotropicFlagUnipotentIffSplitChainTrivial.lean#L71-L79

import Mathlib
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitInclMemExtSubIff
import Definitions.hex_5c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIsotropicFlagParabolicIffSplitPlaceChain
import Definitions.hex_8b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIsotropicFlagUnipotentIffSplitChainTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.AdelicU GlobalTheory.Cusp
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitFlag
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {V : Formalism.BasicNotions.HSpace E} {v : HeightOneSpectrum (𝓞 F)}
variable (hc : Formalism.BasicNotions.CMData F E) (τ : E →ₐ[F] Fv F v)
variable (h : IsCMExt F E hc.sig) (hJ : IsHermND hc.sig V.gram)
variable (𝔉 : IsoFlag V)

theorem GlobalTheory.SplitFlag.flagChain_step_hi (i : Fin 𝔉.k) (j : Fin (2 * 𝔉.k + 1)) (hj : (j : ℕ) + i = 2 * 𝔉.k) :
    flagChain 𝔉 τ j.succ = wPart τ (perp V (𝔉.X i.castSucc)) ∧
      flagChain 𝔉 τ j.castSucc = wPart τ (perp V (𝔉.X i.succ)) := by sorry
