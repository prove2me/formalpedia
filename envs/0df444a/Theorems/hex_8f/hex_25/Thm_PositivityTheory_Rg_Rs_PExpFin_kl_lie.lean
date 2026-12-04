-- Prove2me | Theorems.hex_8f.hex_25.Thm_PositivityTheory_Rg_Rs_PExpFin_kl_lie
-- name    : PositivityTheory.Rg.Rs.PExpFin.kl_lie
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:41:11.789613+00:00
-- url     : https://prove2.me/theorems/8f25c0ab-bfbc-5fbe-a2c9-dc74c9f5e567
-- title:
--   PExp Fin: kl lie
-- statement:
--   The PExp Fin construction uses the kl lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PExpFin.lean#L76-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PExpFin.lean#L76-L96

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_52.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermUnipotentIntegralVariant
import Definitions.hex_68.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAutomorphicCriterion
import Definitions.hex_db.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Polynomial Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.PExpFin
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}

theorem PositivityTheory.Rg.Rs.PExpFin.kl_lie {r : ℕ} {s : ℝ} {p : ℂ[X]} {F : Sm E N} (h : Kl r s p F.1) (X : Lie E N) :
    Kl r s p (lie E N X F).1 := by sorry
