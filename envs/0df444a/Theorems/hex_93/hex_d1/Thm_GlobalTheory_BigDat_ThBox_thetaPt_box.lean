-- Prove2me | Theorems.hex_93.hex_d1.Thm_GlobalTheory_BigDat_ThBox_thetaPt_box
-- name    : GlobalTheory.BigDat.ThBox.thetaPt_box
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T04:05:53.346798+00:00
-- url     : https://prove2.me/theorems/93d15f45-7049-5dbc-b5aa-36244fb60234
-- title:
--   Th Box: theta Pt box
-- statement:
--   The Th Box construction uses the theta Pt box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsThetaFunOMul.lean#L105-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsThetaFunOMul.lean#L105-L139

import Mathlib
import Definitions.hex_6b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenPtSubset
import Definitions.hex_ad.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTransportAdelicSchwartzThetaTrans
import Definitions.hex_f2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramHspOf
import Definitions.hex_5b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddCharStatement
import Definitions.hex_1d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondegStatement
import Definitions.hex_04.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNegTraceZeroInvHermitianUnimodularStatement
import Definitions.hex_63.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaFunOMul
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacAny
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU GlobalTheory.WeilM
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA skewGram mulG colV adjV₁)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At latAtV realAd evI)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.BigDat
open GlobalTheory GlobalTheory.BigDat GlobalTheory.BigDat.ThBox
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {i j : ℕ}

theorem GlobalTheory.BigDat.ThBox.thetaPt_box : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (W : G.Weil) (M : Vol G) (t : T) (i j : ℕ) (e : Num G i j) (Bs : Base D.host.F D.host.E) (Γ : GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.Geo G i j) (X : Chars D.host.F D.host.E)
    (om : Rep D.sp.cm.sig Γ.V Γ.W) (om' : Rep D.sp.cm.sig Γ.V' Γ.W), IsTripleOf W M t i j e Bs Γ X → IsTriple Bs Γ X om om' →
    (∀ Φ ∈ schA D.host.F (Ix G i j), ∀ Φ' ∈ schA D.host.F (Ix G i j), thetaPt Γ W.ψ (Φ + Φ') = thetaPt Γ W.ψ Φ + thetaPt Γ W.ψ Φ') ∧
    (∀ Φ ∈ schA D.host.F (Ix G i j), ∀ Φ' ∈ schA D.host.F (Ix G i j), thetaPt Γ W.ψ Φ = thetaPt Γ W.ψ Φ' → Φ = Φ') ∧
    ∀ (f₁ : HomV G i j → ℂ) (f₂ : HomW G i j → ℂ), IsThetaFunO W.ψ _ _ f₁ → IsThetaFunO W.ψ _ _ f₂ →
      ∃ Φ ∈ schA D.host.F (Ix G i j), thetaPt Γ W.ψ Φ = box e f₁ f₂ := by sorry
