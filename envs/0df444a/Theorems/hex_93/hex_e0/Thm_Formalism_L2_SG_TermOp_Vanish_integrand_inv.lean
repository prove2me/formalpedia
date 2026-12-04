-- Prove2me | Theorems.hex_93.hex_e0.Thm_Formalism_L2_SG_TermOp_Vanish_integrand_inv
-- name    : Formalism.L2.SG.TermOp.Vanish.integrand_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:11:41.322474+00:00
-- url     : https://prove2.me/theorems/93e0586f-a983-5990-a465-78ae3147bc3b
-- title:
--   Vanish: integrand inv
-- statement:
--   The Vanish construction uses the integrand inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/Vanish.lean#L210-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/Vanish.lean#L210-L227

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full Formalism.L2.SG.HidaSetting

theorem Formalism.L2.SG.TermOp.Vanish.integrand_inv (hN : NLamNinf) (hC : ChiTrivialC) {D : D7} {X : HidaSetting D} (Y : Full X)
    {u u' : D.what₂.Word} {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V} (hΛ : Λ ∈ Y.what₂ u) (hΛ' : Λ' ∈ Y.what₂ u')
    (p : GCar X u u' (X.Fu u) (X.Fu u') Λ Λ') :
    ∀ s ∈ ROset X (X.Fu u) (X.Fu u') Λ Λ' p.1.2, ∀ x,
      rk1 (X.Wu u (s * x)) (X.Wu u' (p.1.1.1⁻¹ * (s * x))) = rk1 (X.Wu u x) (X.Wu u' (p.1.1.1⁻¹ * x)) := by sorry
