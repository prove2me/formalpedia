-- Prove2me | Theorems.hex_d0.hex_a2.Thm_GlobalTheory_LastSteps_comp_funLeft_mem
-- name    : GlobalTheory.LastSteps.comp_funLeft_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:55:31.54368+00:00
-- url     : https://prove2.me/theorems/d0a2cbbe-d88b-52a6-b3e3-0906a10baf30
-- title:
--   Last Steps: comp fun Left mem
-- statement:
--   The Last Steps construction uses the comp fun Left mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastTwoStepsGuarded.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastTwoStepsGuarded.lean#L56-L61

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_e5.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainDataGuarded
import Definitions.hex_90.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousOfInvariant
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.LastSteps.comp_funLeft_mem {P : HeightOneSpectrum (𝓞 E)} {a c b : ℕ} (hc : c = 0) (ex : ℕ → ℕ) (B : Submodule (𝓞 E) (Sp E b))
    (x : HomE E a b) :
    x ∘ₗ LinearMap.funLeft E E (Fin.castAdd c) ∈ homS (LocE.lamY P (qOf P) a c ex) B ↔ x ∈ homS (stdAt E a P) B := by sorry
