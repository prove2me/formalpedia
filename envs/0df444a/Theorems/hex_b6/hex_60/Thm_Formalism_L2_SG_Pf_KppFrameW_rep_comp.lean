-- Prove2me | Theorems.hex_b6.hex_60.Thm_Formalism_L2_SG_Pf_KppFrameW_rep_comp
-- name    : Formalism.L2.SG.Pf.KppFrameW.rep_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:13:50.36739+00:00
-- url     : https://prove2.me/theorems/b660ef86-cc57-5679-ac4b-ab5d46739646
-- title:
--   Kpp Frame W: rep comp
-- statement:
--   The Kpp Frame W construction uses the rep comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppFrameW.lean#L182-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppFrameW.lean#L182-L220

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

theorem Formalism.L2.SG.Pf.KppFrameW.rep_comp (hp : p.Prime) (hcard : Nat.card (𝓞 I.E ⧸ w.asIdeal) = p) {r : ℕ}
    {b : Fin m → Fin I.n → I.E} (hb : ∀ k, b k ∈ I.L) {u : Fin r → Fin I.n → I.E ⊗[I.F] Af I.F}
    {v : Fin I.n → I.E ⊗[I.F] Af I.F} {A : Fin r → ZMod p} (hA : RepV w p u v A)
    {P : Matrix (Fin m) (Fin r) (ZMod p)} (hP : ∀ j, RepV w p (fun k => iv I (b k)) (u j) (fun k => P k j)) :
    RepV w p (fun k => iv I (b k)) v (P *ᵥ A) := by sorry
