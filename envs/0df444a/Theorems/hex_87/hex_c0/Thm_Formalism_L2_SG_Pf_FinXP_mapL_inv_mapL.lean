-- Prove2me | Theorems.hex_87.hex_c0.Thm_Formalism_L2_SG_Pf_FinXP_mapL_inv_mapL
-- name    : Formalism.L2.SG.Pf.FinXP.mapL_inv_mapL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:16:19.809973+00:00
-- url     : https://prove2.me/theorems/87c00f13-1f50-5cbb-a6df-13cf41f93d9a
-- title:
--   Fin XP: map L inv map L
-- statement:
--   The Fin XP construction uses the map L inv map L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PairTiesPf.lean#L160-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PairTiesPf.lean#L160-L168

import Mathlib
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_c9.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairTiesPf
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem Formalism.L2.SG.Pf.FinXP.mapL_inv_mapL (δ : S.V ≃ₗ[E] S.V) (hδ : δ ∈ Formalism.HermitianLatticesTheory.isom S.hT) (hδi : δ⁻¹ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    {T₀ : E} (F : LFlag S r T₀) :
    Formalism.L2.SG.Saturated.mapL δ⁻¹ hδi (Formalism.L2.SG.Saturated.mapL δ hδ F) = F := by sorry
