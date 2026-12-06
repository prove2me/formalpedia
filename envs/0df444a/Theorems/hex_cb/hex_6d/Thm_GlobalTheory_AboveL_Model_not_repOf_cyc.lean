-- Prove2me | Theorems.hex_cb.hex_6d.Thm_GlobalTheory_AboveL_Model_not_repOf_cyc
-- name    : GlobalTheory.AboveL.Model.not_repOf_cyc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T17:50:34.581003+00:00
-- url     : https://prove2.me/theorems/cb6d0f31-7f29-516d-9932-93bb2dbc96fd
-- title:
--   Model: not rep Of cyc
-- statement:
--   The Model construction uses the not rep Of cyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/MonodromyZeroIffRestricts.lean#L263-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/MonodromyZeroIffRestricts.lean#L263-L268

import Mathlib
import Definitions.hex_5e.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RestrictsSelf
import Definitions.hex_b8.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsLAdicCharOfUnique_2a51a1e59e9bcb5d
import Definitions.hex_a8.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsLocCompTrivIff_a0637ddb46c00027
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MonodromyZeroIffRestricts
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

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

theorem GlobalTheory.AboveL.Model.not_repOf_cyc (ι : Qbar l ≃+* ℂ) {w : HeightOneSpectrum (𝓞 E)} (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal)
    {A : ValuationSubring Ω} (h : IsPlaceOver A w) {rc} (hrc : IsTheRec h rc) :
    ¬ RepOf (CuspSub.triv E (le_refl 1)) ι ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp (cyc E Ω l)) := by sorry
