-- Prove2me | Theorems.hex_a4.hex_fe.Thm_PositivityTheory_Xgf_norm_sign_smul
-- name    : PositivityTheory.Xgf.norm_sign_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:50:43.332688+00:00
-- url     : https://prove2.me/theorems/a4fe2b71-90f0-485d-aa31-686ad6fecd90
-- title:
--   Xgf: norm sign smul
-- statement:
--   The Xgf construction uses the norm sign smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/UltrametricNormProdSubLt.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/UltrametricNormProdSubLt.lean#L12-L14

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_c9.hex_69.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_UltrametricNormProdSubLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf
variable {A : Type} [NormedField A] [IsUltrametricDist A]

theorem PositivityTheory.Xgf.norm_sign_smul {I : Type} [Fintype I] [DecidableEq I] (σ : Equiv.Perm I) (x : A) :
    ‖Equiv.Perm.sign σ • x‖ = ‖x‖ := by sorry
