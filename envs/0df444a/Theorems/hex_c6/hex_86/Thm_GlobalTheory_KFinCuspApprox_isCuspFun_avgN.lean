-- Prove2me | Theorems.hex_c6.hex_86.Thm_GlobalTheory_KFinCuspApprox_isCuspFun_avgN
-- name    : GlobalTheory.KFinCuspApprox.isCuspFun_avgN
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:47:59.398577+00:00
-- url     : https://prove2.me/theorems/c686823b-9f48-5e19-a662-30fbfb1d64a2
-- title:
--   KFin Cusp Approx: is Cusp Fun avg N
-- statement:
--   The KFin Cusp Approx construction uses the is Cusp Fun avg N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CuspFormAvgIsCusp.lean#L13-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CuspFormAvgIsCusp.lean#L13-L70

import Mathlib
import Definitions.hex_e0.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KStabEmpty
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_ad.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspFormAvgIsCusp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp
open GlobalTheory GlobalTheory.KFinCuspApprox

theorem GlobalTheory.KFinCuspApprox.isCuspFun_avgN : ∀ {D : D7} (θ : InfFam D), IsInfFam θ → GlobalTheory.FunPr.Hypotheses₂ → ∀ (N : GlobalTheory.Grid.Node D)
    (τ : D.what₂.Tau) (e : Formalism.REAL.KG (N.M.ε τ) → ℂ), Continuous e → ∀ φ : GA D N.V → ℂ, IsAutFunSm θ N.V φ →
    IsCuspFun N.V φ → IsCuspFun N.V (GlobalTheory.KFinCuspApprox.avgN θ N τ e φ) := by sorry
