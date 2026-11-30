-- Prove2me | Theorems.hex_53.hex_43.Thm_MassDataMassesW_NRatW_nfin_of_ratN
-- name    : MassDataMassesW.NRatW.nfin_of_ratN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:54:35.208715+00:00
-- url     : https://prove2.me/theorems/5343dc6a-bed0-51fe-94c2-d48364f93522
-- title:
--   NRat W: nfin of rat N
-- statement:
--   The NRat W construction uses the nfin of rat N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/NfinOfRatN.lean#L70-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/NfinOfRatN.lean#L70-L88

import Definitions.hex_84.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SumKfMulZREqZero
import Definitions.hex_4f.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NfinOfRatN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Matrix NumberField
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
open MassDataMassesW MassDataMassesW.NRatW
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem MassDataMassesW.NRatW.nfin_of_ratN (γ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) (x : X.B.I.Gf)
    (hx : X.B.I.fmat x = γ.map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F))) (hR : RatN X.eR (Kf X X.eR) γ) :
    x ∈ X.NfinU u := by sorry
