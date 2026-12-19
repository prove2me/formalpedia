-- Prove2me | Theorems.hex_98.hex_eb.Thm_GlobalTheory_PlainMono_ne_nu_one
-- name    : GlobalTheory.PlainMono.ne_nu_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T01:10:07.340116+00:00
-- url     : https://prove2.me/theorems/98eba245-0708-58d3-a437-ad18b6d2905c
-- title:
--   Plain Mono: ne nu one
-- statement:
--   The Plain Mono construction uses the ne nu one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PlainTorOfMono0.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PlainTorOfMono0.lean#L47-L53

import Mathlib
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_5c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSegmentPolynomialOfHasSupport
import Definitions.hex_be.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericUnlinkedGLOutright
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_09.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMono0LpCharLpSp
import Definitions.hex_21.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NoMonodromyOfMemWeilDeligneListSum
import Definitions.hex_38.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlainTorOfMono0
import Theorems.hex_e4.hex_59.Thm_GlobalTheory_LocGL_IrrGL_IsEssSqInt_nu
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GalCut GlobalTheory.RoadU GlobalTheory.AboveL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.PlainMono
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.PlainMono.ne_nu_one {a : Weil h →* (w.adicCompletion E)ˣ} {ha : IsLocalArtin h a}
    {rc : IrrGL (w.adicCompletion E) → WD h} (L : UpperTheory.Zero.LLC.LawsT a ha rc) {ρ : IrrGL (w.adicCompletion E)}
    (hρ : ρ.IsCusp) : ρ ≠ ρ.nu 1 := by sorry
