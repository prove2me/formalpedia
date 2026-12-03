-- Prove2me | Theorems.hex_56.hex_f1.Thm_Formalism_L2_Col_pow_sub_tmul
-- name    : Formalism.L2.Col.pow_sub_tmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T06:59:54.199038+00:00
-- url     : https://prove2.me/theorems/56f15ea5-cc23-5e13-bfde-5b427fea1846
-- title:
--   Col: pow sub tmul
-- statement:
--   The Col construction uses the pow sub tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L369-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L369-L379

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open TensorProduct
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable (L : Type) [Field L] [Algebra K L]
variable {L} {op : I → End K V}

theorem Formalism.L2.Col.pow_sub_tmul (f : End K V) (a : K) (k : ℕ) (v : V) :
    ((f.baseChange L - algebraMap K L a • (1 : End L (L ⊗[K] V))) ^ k) ((1 : L) ⊗ₜ[K] v) =
      (1 : L) ⊗ₜ[K] (((f - a • (1 : End K V)) ^ k) v) := by sorry
