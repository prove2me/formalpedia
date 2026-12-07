-- Prove2me | Theorems.hex_96.hex_ad.Thm_GlobalTheory_DblVacAny_dbl_eigen
-- name    : GlobalTheory.DblVacAny.dbl_eigen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:10:08.88926+00:00
-- url     : https://prove2.me/theorems/96adc11c-b674-5d1c-88e0-a2f832482798
-- title:
--   Dbl Vac Any: dbl eigen
-- statement:
--   The Dbl Vac Any construction uses the dbl eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoubledWeilSplitPlaceVacuumEigenfunction.lean#L206-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoubledWeilSplitPlaceVacuumEigenfunction.lean#L206-L342

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_2d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryElementActsLocalOperatorAtPlace
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_db.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemAdelicSchwartzSpaceNumberFieldOfMem
import Definitions.hex_1e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorLatticeStabiliserRightPreservesVacuu
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_79.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergEigenLatticePointAtPlaceLocalIdentity
import Definitions.hex_d6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLocalImageLatticeSupportedAtPlace
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeLocalDarbouxCoordsBounded
import Definitions.hex_b0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLocalSubgroupFirstProjEqAnnihilator
import Definitions.hex_3c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergEigenProportionalLocalField
import Definitions.hex_27.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatAtVSelfDual
import Definitions.hex_b1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubledWeilSplitPlaceVacuumEigenfunction
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacAny
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.DblVacAny.dbl_eigen (σ : E →ₐ[F] E) {n d : ℕ} (X : Spc F E n) (Y : Spc F E d) (hX : X.L.IsLattice E)
    (hY : Y.L.IsLattice E) (M : Model σ X Y) (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) (v : Pl F) (hunr : PsiUnr ψ v)
    (hsd : ∀ z : Matrix (Fin n) (Fin d) (AE F E), At (evFin F v) z → (z ∈ latAtV X Y v ↔ ∀ γ ∈ latAtV X Y v,
      ψ (symp (R := AF F) (cA σ) (-1) (incM F X.J) (incM F Y.J) z γ) = 1))
    (φ : (Fin n × Fin d → Fv F v) → ℂ) (hφ : M.IsVac ψ v φ)
    (dd : Darboux (symp (cA σ) (-1 : AE F E) (incM F X.J) (dbl (incM F Y.J))) ((Fin n × Fin d) ⊕ (Fin n × Fin d)))
    (omd : GlobalTheory.DblVac.UD σ Y →* Module.End ℂ (((Fin n × Fin d) ⊕ (Fin n × Fin d) → AF F) → ℂ))
    (hdc : IsDblCoord (cA σ) (-1 : AE F E) (incM F X.J) (incM F Y.J) M.co dd)
    (hU : IsUSplitting (adeleClass F) ψ dd (actB (cA σ)) omd)
    (r : (Fin n × Fin d → AF F) → ℂ) (hr : Rest (evFin F v) φ r) (g : GlobalTheory.DblVac.UD σ Y)
    (hg : g ∈ GlobalTheory.DblVac.KD σ Y v) : ∃ μ : ℂ,
      omd g (boxFun (tens (evFin F v) φ r) (fun x => star (tens (evFin F v) φ r x))) =
        μ • boxFun (tens (evFin F v) φ r) (fun x => star (tens (evFin F v) φ r x)) := by sorry
