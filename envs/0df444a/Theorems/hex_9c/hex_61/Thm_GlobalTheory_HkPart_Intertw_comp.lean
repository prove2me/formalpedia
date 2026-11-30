-- Prove2me | Theorems.hex_9c.hex_61.Thm_GlobalTheory_HkPart_Intertw_comp
-- name    : GlobalTheory.HkPart.Intertw.comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:37:07.600326+00:00
-- url     : https://prove2.me/theorems/9c61d69a-8f5d-54c7-821e-db13c620c084
-- title:
--   Intertw: comp
-- statement:
--   The Intertw construction uses the comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/FinrankPartTrivialMulRel.lean#L110-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/FinrankPartTrivialMulRel.lean#L110-L116

import Mathlib
import Definitions.hex_22.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocallyCompactSpaceOfIsClosed
import Definitions.hex_c6.hex_60.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FinrankPartTrivialMulRel
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Mt.Adelic
open GlobalTheory GlobalTheory.HkPart
variable {E G V M M' M'' : Type} [Field E] [Group G] [AddCommGroup V] [Module E V]
  [AddCommGroup M] [Module E M] [AddCommGroup M'] [Module E M'] [AddCommGroup M''] [Module E M'']
variable {π : Representation E G V} {K : Subgroup G} {R : HeckeRel E K M}

theorem GlobalTheory.HkPart.Intertw.comp {R : HeckeRel E K M} {R' : HeckeRel E K M'} {R'' : HeckeRel E K M''} {f : M →ₗ[E] M'}
    {g : M' →ₗ[E] M''} (hf : Intertw R R' f) (hg : Intertw R' R'' g) : Intertw R R'' (g ∘ₗ f) := by sorry
