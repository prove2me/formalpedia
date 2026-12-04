-- Prove2me | Theorems.hex_cb.hex_75.Thm_P2M_Formalism_L2_SG_Pf_KppFrameW_natSmul_Lq__86dd479b2454
-- name    : P2M_Formalism_L2_SG_Pf_KppFrameW_natSmul_Lq__86dd479b2454
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:39.585576+00:00
-- url     : https://prove2.me/theorems/cb7592c6-bc35-5387-98bb-98ff96857c27
-- title:
--   P2 M Formalism L2 SG Pf Kpp Frame W nat Smul Lq  86dd479b2454: P2 M Formalism L2 SG Pf Kpp Frame W nat Smul Lq  86dd479b2454
-- statement:
--   The P2 M Formalism L2 SG Pf Kpp Frame W nat Smul Lq  86dd479b2454 construction uses the P2 M Formalism L2 SG Pf Kpp Frame W nat Smul Lq  86dd479b2454 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppFrameW.lean#L143-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppFrameW.lean#L143-L145

import Mathlib
import Definitions.hex_72.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRho
import Definitions.hex_e9.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFrameW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppFrameW
attribute [local instance] Ideal.Quotient.field
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.AllRowsRho
variable {I : AutInst} {w : HeightOneSpectrum (𝓞 I.E)} {p : ℕ} {m : ℕ}

theorem P2M_Formalism_L2_SG_Pf_KppFrameW_natSmul_Lq__86dd479b2454 (k : ℕ) {z : Fin I.n → I.E ⊗[I.F] Af I.F} (hz : z ∈ Lq I w) :
    (k : I.E ⊗[I.F] Af I.F) • z ∈ Lq I w := by sorry

alias «Formalism».«L2».«SG».«Pf».«KppFrameW».«natSmul_Lq'» := P2M_Formalism_L2_SG_Pf_KppFrameW_natSmul_Lq__86dd479b2454
