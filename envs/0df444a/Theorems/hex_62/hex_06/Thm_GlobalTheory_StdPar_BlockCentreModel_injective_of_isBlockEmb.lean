-- Prove2me | Theorems.hex_62.hex_06.Thm_GlobalTheory_StdPar_BlockCentreModel_injective_of_isBlockEmb
-- name    : GlobalTheory.StdPar.BlockCentreModel.injective_of_isBlockEmb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:30:46.266961+00:00
-- url     : https://prove2.me/theorems/62062d27-1521-568c-8364-966dcd553a98
-- title:
--   Block Centre Model: injective of is Block Emb
-- statement:
--   The Block Centre Model construction uses the injective of is Block Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/InjectiveOfIsBlockEmb.lean#L35-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/InjectiveOfIsBlockEmb.lean#L35-L58

import Mathlib
import Definitions.hex_44.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeviBlockCentreFinite_d841507d59ef167d
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_6e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockEmb
import Definitions.hex_ec.hex_c9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfIsBlockEmb_fa78b752f488469b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open Formalism.UG (cT)
open scoped TensorProduct
open GlobalTheory GlobalTheory.StdPar GlobalTheory.StdPar.BlockCentreModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}

theorem GlobalTheory.StdPar.BlockCentreModel.injective_of_isBlockEmb (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) {l d : ℕ} {hl : l + d ≤ r}
    {ι : GlobalTheory.CuspRep.GA E d →* GAd σ J} (hι : GlobalTheory.BlockForms.IsBlockEmb σ J X Y hl ι) : Function.Injective ι := by sorry
