-- Prove2me | Theorems.hex_77.hex_e4.Thm_Formalism_L2_SG_Pf_LocJEq_smap_measEmb
-- name    : Formalism.L2.SG.Pf.LocJEq.smap_measEmb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:58:10.426275+00:00
-- url     : https://prove2.me/theorems/77e48179-165b-5b40-8a82-16ae5538f30b
-- title:
--   Loc JEq: smap meas Emb
-- statement:
--   The Loc JEq construction uses the smap meas Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocJEqMeas.lean#L73-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocJEqMeas.lean#L73-L110

import Mathlib
import Definitions.hex_69.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocJEq
import Definitions.hex_2f.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocJEqMeas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.RealObj
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocJEq
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ)

theorem Formalism.L2.SG.Pf.LocJEq.smap_measEmb (τ : D.what₂.Tau) (γ : Formalism.REAL.UJ (X.B.I.ε (vOf X τ))) : MeasurableEmbedding (Smap C τ γ) := by sorry
