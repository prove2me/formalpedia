-- Prove2me | Theorems.hex_7c.hex_48.Thm_Formalism_L2_SG_Pf_KppFrameW_redMatB_rep
-- name    : Formalism.L2.SG.Pf.KppFrameW.redMatB_rep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:22:39.652688+00:00
-- url     : https://prove2.me/theorems/7c483173-ddca-5536-b9a3-0c1264b528ae
-- title:
--   Kpp Frame W: red Mat B rep
-- statement:
--   The Kpp Frame W construction uses the red Mat B rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppFrameW.lean#L242-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppFrameW.lean#L242-L244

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

theorem Formalism.L2.SG.Pf.KppFrameW.redMatB_rep {b : Fin m → Fin I.n → I.E} {x : I.Gf} {M : Matrix (Fin m) (Fin m) (ZMod p)}
    (h : RedMatB I w p b x M) (i : Fin m) :
    RepV w p (fun j => iv I (b j)) (I.fmat x *ᵥ iv I (b i)) (fun j => M j i) := by sorry
