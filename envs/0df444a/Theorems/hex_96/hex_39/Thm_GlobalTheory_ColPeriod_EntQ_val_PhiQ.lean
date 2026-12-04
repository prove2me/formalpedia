-- Prove2me | Theorems.hex_96.hex_39.Thm_GlobalTheory_ColPeriod_EntQ_val_PhiQ
-- name    : GlobalTheory.ColPeriod.EntQ.val_PhiQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:09:18.225131+00:00
-- url     : https://prove2.me/theorems/96398145-35c6-50cd-9385-4bbb246f55ba
-- title:
--   Ent Q: val Phi Q
-- statement:
--   The Ent Q construction uses the val Phi Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntOfHomAt.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntOfHomAt.lean#L46-L51

import Mathlib
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
import Definitions.hex_6d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntOfHomAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV
open GlobalTheory.GO.ChRoot GlobalTheory.TopStep
open GlobalTheory GlobalTheory.ColPeriod GlobalTheory.ColPeriod.EntQ
variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.ColPeriod.EntQ.val_PhiQ (q : ℕ) (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (k₀ r c' n' c n : ℕ) (x) :
    w.valuation K (LocE.PhiQ q χ k₀ r c' n' c n x) ≤ 1 := by sorry
