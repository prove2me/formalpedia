-- Prove2me | Theorems.hex_87.hex_ed.Thm_P2M_Formalism_L2_SG_Pf_SatGramActL_roset_conj__82ce454e504b
-- name    : P2M_Formalism_L2_SG_Pf_SatGramActL_roset_conj__82ce454e504b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:16.0659+00:00
-- url     : https://prove2.me/theorems/87ed9efe-4dd4-5ff2-9256-4b96856f54cb
-- title:
--   P2 M Formalism L2 SG Pf Sat Gram Act L roset conj  82ce454e504b: P2 M Formalism L2 SG Pf Sat Gram Act L roset conj  82ce454e504b
-- statement:
--   The P2 M Formalism L2 SG Pf Sat Gram Act L roset conj  82ce454e504b construction uses the P2 M Formalism L2 SG Pf Sat Gram Act L roset conj  82ce454e504b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SatGramActL.lean#L153-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SatGramActL.lean#L153-L166

import Mathlib
import Definitions.hex_50.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLStmt
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramActL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word}

theorem P2M_Formalism_L2_SG_Pf_SatGramActL_roset_conj__82ce454e504b {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V} {x0 : X.B.I.GA} {β : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hx : RatLink X x0 β) (hβ : β ∈ Saturated.AutF Λ (lf D (X.Fu u))) (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    {y : X.B.I.Ginf} (hy : y ∈ ROset X (X.Fu u) (X.Fu u') Λ Λ' (β * γ)) :
    x0.1⁻¹ * y * x0.1 ∈ ROset X (X.Fu u) (X.Fu u') Λ Λ' γ := by sorry

alias «Formalism».«L2».«SG».«Pf».«SatGramActL».«roset_conj'» := P2M_Formalism_L2_SG_Pf_SatGramActL_roset_conj__82ce454e504b
