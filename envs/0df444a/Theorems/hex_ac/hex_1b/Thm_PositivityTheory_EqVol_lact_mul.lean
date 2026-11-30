-- Prove2me | Theorems.hex_ac.hex_1b.Thm_PositivityTheory_EqVol_lact_mul
-- name    : PositivityTheory.EqVol.lact_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:42:25.309246+00:00
-- url     : https://prove2.me/theorems/ac1b5a63-bef2-5ef6-a2c0-3a0dabea8623
-- title:
--   Eq Vol: lact mul
-- statement:
--   The Eq Vol construction uses the lact mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/RmulScalOne.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/RmulScalOne.lean#L31-L32

import Definitions.hex_42.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowEqOneOfIsIntegralOfMulComplexConjEqOneAlt
import Definitions.hex_63.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RootOfUnityEqOneOfSubOneMemSpan
import Definitions.hex_f2.hex_07.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemIdealSmulTopIffForallDual
import Definitions.hex_87.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealInfSmulTopOfProjective
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
import Definitions.hex_4d.hex_bc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InfSpanNeBot
import Definitions.hex_24.hex_fc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_RmulScalOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.L2DbarEstimates
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {Ψ : Finset (E →+* ℂ)}
omit [NumberField E] [IsCMField E]

theorem PositivityTheory.EqVol.lact_mul (a b : GL (Fin r) E) (x : Frame Ψ r) : lact (a * b) x = lact a (lact b x) := by sorry
