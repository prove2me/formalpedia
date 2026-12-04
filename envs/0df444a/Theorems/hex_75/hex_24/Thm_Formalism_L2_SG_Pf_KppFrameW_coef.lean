-- Prove2me | Theorems.hex_75.hex_24.Thm_Formalism_L2_SG_Pf_KppFrameW_coef
-- name    : Formalism.L2.SG.Pf.KppFrameW.coef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:29:39.078023+00:00
-- url     : https://prove2.me/theorems/752490ea-f808-5cb9-84d3-49276fa3a3fb
-- title:
--   Kpp Frame W: coef
-- statement:
--   The Kpp Frame W construction uses the coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppFrameW.lean#L122-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppFrameW.lean#L122-L141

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

theorem Formalism.L2.SG.Pf.KppFrameW.coef [NeZero p] {r : ℕ} {frd u : Fin r → Fin I.n → I.E ⊗[I.F] Af I.F} (hfrd : ∀ i, frd i ∈ I.Lf)
    (hu : ∀ j, u j ∈ I.Lf) (hg : GramW w u frd) {v : Fin I.n → I.E ⊗[I.F] Af I.F} {a : Fin r → ZMod p}
    (hv : RepV w p u v a) (i : Fin r) : CongW (w := w) p (hhat I (frd i) v) (a i) := by sorry
