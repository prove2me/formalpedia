-- Prove2me | Theorems.hex_50.hex_94.Thm_GlobalTheory_CompanionTheory_RatioBase_emb_snd_ne
-- name    : GlobalTheory.CompanionTheory.RatioBase.emb_snd_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:24.990277+00:00
-- url     : https://prove2.me/theorems/50947fb5-ef73-5e24-8ed1-a5d395590b5c
-- title:
--   Ratio Base: emb snd ne
-- statement:
--   The Ratio Base construction uses the emb snd ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L338-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L338-L341

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatioBase
variable {F : Type} [Field F] [NumberField F]
attribute [-instance] HeckeCharacterZeroLocus.SiegelWeilU.measAF

theorem GlobalTheory.CompanionTheory.RatioBase.emb_snd_ne {v w : HeightOneSpectrum (𝓞 F)} (h : w ≠ v) (u : (Fv F v)ˣ) (a : (AF F)ˣ) :
    ((emb v u * a : (AF F)ˣ) : AF F).2 w = (a : AF F).2 w := by sorry
