-- Prove2me | Theorems.hex_6b.hex_25.Thm_GlobalTheory_ThK_Dbl_lD_schr
-- name    : GlobalTheory.ThK.Dbl.lD_schr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:01:48.797489+00:00
-- url     : https://prove2.me/theorems/6b25905e-ecdf-5b09-8f7f-adde87df4beb
-- title:
--   Dbl: l D schr
-- statement:
--   The Dbl construction uses the l D schr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ThetaBox.lean#L53-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ThetaBox.lean#L53-L66

import Definitions.hex_d9.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SliceSeminorm
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_3e.hex_96.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsEqAdelicCharMul
import Definitions.hex_6b.hex_54.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumStarAndSchAStar
import Definitions.hex_5c.hex_60.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThetaBox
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GroundTheory.Automorphic.GJMatrix GroundTheory.Global
attribute [local instance 100000] measurableSpace_adeleRing
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
  {Φ : (κ ⊕ κ → AF F) → ℂ}

theorem GlobalTheory.ThK.Dbl.lD_schr (h : IsStd ψ) {ξ : F} (e : ∀ x, ψ x = (adelicChar F (algebraMap F (AF F) ξ * x) : ℂ))
    (hΦ : Φ ∈ schA F (κ ⊕ κ)) (a a' b b' : κ → AF F) :
    lD F κ (schr ψ (Sum.elim a a', Sum.elim b b') Φ) = ψ (⅟(2 : AF F) * (a ⬝ᵥ b + a' ⬝ᵥ b') - a' ⬝ᵥ (b + b')) *
      adelicFourierPi F (sl (a - a') Φ) (algebraMap F (AF F) ξ • (b + b')) := by sorry
