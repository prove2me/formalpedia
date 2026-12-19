-- Prove2me | Theorems.hex_8c.hex_91.Thm_PositivityTheory_RgUd_Exp_Comm_prodIrr_swap_isIrreducible
-- name    : PositivityTheory.RgUd.Exp.Comm.prodIrr_swap_isIrreducible
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:43:52.599977+00:00
-- url     : https://prove2.me/theorems/8c91db53-5232-55e1-9661-844b93361fb2
-- title:
--   Comm: prod Irr swap is Irreducible
-- statement:
--   The Comm construction uses the prod Irr swap is Irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/ContragredientSwap/IsIrreducibleOfContraSwap.lean#L43-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/ContragredientSwap/IsIrreducibleOfContraSwap.lean#L43-L75

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalPairIrreducibleProduct
import Definitions.hex_7c.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_ContragredientSwap_IsIrreducibleOfContraSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open scoped TensorProduct
open GlobalTheory.CompanionTheory.BZSegComm
open Zc.Cos (invT)
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp PositivityTheory.RgUd.Exp.Comm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.Exp.Comm.prodIrr_swap_isIrreducible (F G : Fin 2 → IrrGL k) (e₀ : G 0 = F 1) (e₁ : G 1 = F 0) {N : ℕ}
    (hd : ∑ a, (F a).1 = N) (hd' : ∑ a, (G a).1 = N) (hX : (prodIrr F hd).IsIrreducible) :
    (prodIrr G hd').IsIrreducible := by sorry
