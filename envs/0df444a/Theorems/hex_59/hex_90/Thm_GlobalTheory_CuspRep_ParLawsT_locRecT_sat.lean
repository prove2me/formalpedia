-- Prove2me | Theorems.hex_59.hex_90.Thm_GlobalTheory_CuspRep_ParLawsT_locRecT_sat
-- name    : GlobalTheory.CuspRep.ParLawsT.locRecT_sat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:36:42.203886+00:00
-- url     : https://prove2.me/theorems/599007c9-d233-597f-a629-402245b8d191
-- title:
--   Par Laws T: loc Rec T sat
-- statement:
--   The Par Laws T construction uses the loc Rec T sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHasSatakeOfUnrT.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHasSatakeOfUnrT.lean#L41-L45

import Mathlib
import Definitions.hex_26.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRecTLocRecT
import Definitions.hex_a0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSphericalIffUnrOfLawsT
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecTExistsIff
import Definitions.hex_05.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasSatakeOfUnrT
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
open NumberField IsDedekindDomain ValuativeRel Matrix Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SatakeFlip GlobalTheory.CuspRep GlobalTheory.CuspRep.ParLawsT
open GlobalTheory.Mem.Chr hiding HChar
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.ParLawsT
open GlobalTheory.CuspRep.ParLaws
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {a : ℕ}

theorem GlobalTheory.CuspRep.ParLawsT.locRecT_sat (hT : UpperTheory.Zero.LLC.RecTExists) (h : IsPlaceOver A w) (σ : IrrRep (GL (Fin a) (w.adicCompletion E)))
    {α : Fin a → ℂˣ} (hα : HasSatake σ.ρ α) : locRecT hT h (cls σ) = WD.mk (WDRep.diag h fun i => (α i)⁻¹) := by sorry
