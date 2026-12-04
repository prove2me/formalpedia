-- Prove2me | Theorems.hex_4b.hex_6a.Thm_GlobalTheory_LvT_Inh_mem_unitOff
-- name    : GlobalTheory.LvT.Inh.mem_unitOff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:05:52.19151+00:00
-- url     : https://prove2.me/theorems/4b6aa864-72ec-5fd7-9202-2a5f0f91f604
-- title:
--   Inh: mem unit Off
-- statement:
--   The Inh construction uses the mem unit Off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemUnitOff.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemUnitOff.lean#L68-L73

import Mathlib
import Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_InfiniteGroup
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Inh
open Formalism.BasicNotions Classical NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.product_first_zeroth_parts (Ow ten blk CSpan IntSpan wSh)

theorem GlobalTheory.LvT.Inh.mem_unitOff {K : Type} [Field K] [NumberField K] [StarRing K] (P : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (g : GL (Fin n) K) : g ∈ unitOff P n ↔ (g : Matrix (Fin n) (Fin n) K)ᴴ * (g : Matrix (Fin n) (Fin n) K) = 1 ∧
      ∀ Q : HeightOneSpectrum (𝓞 K), Q ≠ P → Q ≠ Formalism.L2.Col.conjPrime₂ P → IntGL (valO Q) g := by sorry
