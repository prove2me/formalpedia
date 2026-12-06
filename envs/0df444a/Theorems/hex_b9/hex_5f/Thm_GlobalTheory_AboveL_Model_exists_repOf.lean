-- Prove2me | Theorems.hex_b9.hex_5f.Thm_GlobalTheory_AboveL_Model_exists_repOf
-- name    : GlobalTheory.AboveL.Model.exists_repOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T17:50:22.215763+00:00
-- url     : https://prove2.me/theorems/b95f9ba4-f21b-55a2-b920-0c6c8707e087
-- title:
--   Model: exists rep Of
-- statement:
--   The Model construction uses the exists rep Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/MonodromyZeroIffRestricts.lean#L253-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/MonodromyZeroIffRestricts.lean#L253-L257

import Mathlib
import Definitions.hex_5e.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RestrictsSelf
import Definitions.hex_b8.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsLAdicCharOfUnique_2a51a1e59e9bcb5d
import Definitions.hex_a8.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsLocCompTrivIff_a0637ddb46c00027
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MonodromyZeroIffRestricts
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.TheRec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.AboveL GlobalTheory.AboveL.Model
variable {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem GlobalTheory.AboveL.Model.exists_repOf (H : GlobalTheory.Published.PolarizedGaloisRepPublished) (ha : 1 ≤ a) {π : CuspSub E a} (hπ : RegPol π)
    (ι : Qbar l ≃+* ℂ) : ∃ r : G E Ω →* GL (Fin a) (Qbar l), RepOf π ι r := by sorry
