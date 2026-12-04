-- Prove2me | Theorems.hex_4e.hex_11.Thm_P2M_GlobalTheory_TwPerSelfDual_embH_injective__9f7e86ee69af
-- name    : P2M_GlobalTheory_TwPerSelfDual_embH_injective__9f7e86ee69af
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:41.778171+00:00
-- url     : https://prove2.me/theorems/4e1141a4-c494-52e8-9f49-56c49ff32a3c
-- title:
--   P2 M Global Theory Tw Per Self Dual emb H injective  9f7e86ee69af: P2 M Global Theory Tw Per Self Dual emb H injective  9f7e86ee69af
-- statement:
--   The P2 M Global Theory Tw Per Self Dual emb H injective  9f7e86ee69af construction uses the P2 M Global Theory Tw Per Self Dual emb H injective  9f7e86ee69af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AltENsmulLeft.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AltENsmulLeft.lean#L31-L39

import Mathlib
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianCocycleIntegralOfLocalStatement
import Definitions.hex_31.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNotMemDvdLocallyAway
import Definitions.hex_d6.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AltENsmulLeft
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TwPerSelfDual
open Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.Th1.H
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ι : Type} [Fintype ι] {a b : ℕ}

theorem P2M_GlobalTheory_TwPerSelfDual_embH_injective__9f7e86ee69af [Nonempty ι] (emb : ι → E →+* ℂ) {δ : ℂ} (hδ : δ ≠ 0) :
    Function.Injective (embH emb δ : HomE E a b → VV ι a b) := by sorry

alias «GlobalTheory».«TwPerSelfDual».«embH_injective'» := P2M_GlobalTheory_TwPerSelfDual_embH_injective__9f7e86ee69af
