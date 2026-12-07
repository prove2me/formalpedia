-- Prove2me | Theorems.hex_7a.hex_50.Thm_GlobalTheory_CompanionTheory_BasePsi_Den_valued_algebraMap
-- name    : GlobalTheory.CompanionTheory.BasePsi.Den.valued_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:49:34.731662+00:00
-- url     : https://prove2.me/theorems/7a50d951-5c3d-5a6c-ae62-ab0bc7841459
-- title:
--   Den: valued algebra Map
-- statement:
--   The Den construction uses the valued algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundedDenominatorsCompactIdeleSet.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundedDenominatorsCompactIdeleSet.lean#L15-L17

import Mathlib
import Definitions.hex_eb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_6c.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedDenominatorsCompactIdeleSet
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d6.hex_d1.Thm_GlobalTheory_CompanionTheory_SW_GoodInt_valued_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1 GlobalTheory.CompanionTheory.BasePsi
open scoped ENNReal NNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasePsi GlobalTheory.CompanionTheory.BasePsi.Den
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.BasePsi.Den.valued_algebraMap (v : HeightOneSpectrum (𝓞 F)) (t : F) :
    Valued.v (algebraMap F (Fv F v) t) = v.valuation F t := by sorry
