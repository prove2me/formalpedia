-- Prove2me | Theorems.hex_9f.hex_fb.Thm_Formalism_L2_SG_Pf_KppLoc_sum_eq
-- name    : Formalism.L2.SG.Pf.KppLoc.sum_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:34:24.263633+00:00
-- url     : https://prove2.me/theorems/9ffb8256-eab8-58b9-abeb-c3fdeb683919
-- title:
--   Kpp Loc: sum eq
-- statement:
--   The Kpp Loc construction uses the sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppLocC.lean#L123-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppLocC.lean#L123-L163

import Mathlib
import Definitions.hex_83.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLocS
import Definitions.hex_3e.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLocC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Finset
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppLoc
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.KppFrameW Formalism.L2.SG.Pf.KppIdx
  Formalism.L2.SG.Pf.AllRowsKpp Formalism.MainNotions.ArithmeticCylinders
variable {D : D7} (X : HidaSetting D)
variable {w : HeightOneSpectrum (𝓞 X.B.I.E)} {p : ℕ}

theorem Formalism.L2.SG.Pf.KppLoc.sum_eq (ob : Bool) {N N' : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod p)}
    (hinv : ∀ i, i + 1 < D.R.r → entN N' i (i + 1) = -entN N i (i + 1)) :
    tW (D := D) ob N + tWc (D := D) ob N' = phiJ D.R.k D.R.rS (dM D.R.rS D.R.k ob * N * dM D.R.rS D.R.k ob) := by sorry
