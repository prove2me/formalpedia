-- Prove2me | Theorems.hex_61.hex_8c.Thm_GlobalTheory_LevMuDet_h90_mem_U1_of_involutive
-- name    : GlobalTheory.LevMuDet.h90_mem_U1_of_involutive
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T22:36:07.342405+00:00
-- url     : https://prove2.me/theorems/618ce065-988d-5a77-b43c-8ded627fac4f
-- title:
--   Lev Mu Det: h90 mem U1 of involutive
-- statement:
--   The Lev Mu Det construction uses the h90 mem U1 of involutive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MuCharacterDetLevelEqLocalTameProduct.lean#L153-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MuCharacterDetLevelEqLocalTameProduct.lean#L153-L162

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpan
import Definitions.hex_b4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DetIntOfLevel
import Definitions.hex_f9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuCharacterDetLevelEqLocalTameProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevMuDet
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv Formalism.L2.Host
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LevMuDet.h90_mem_U1_of_involutive (σ : E →ₐ[F] E) (hσ : ∀ a, σ (σ a) = a) (k : (AfE F E)ˣ) : h90 σ k ∈ U1 σ := by sorry
