-- Prove2me | Theorems.hex_b9.hex_dc.Thm_P2M_PositivityTheory_ThKW_SerA_phase_two__67de5c9f17a4
-- name    : P2M_PositivityTheory_ThKW_SerA_phase_two__67de5c9f17a4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:04:11.30204+00:00
-- url     : https://prove2.me/theorems/b9dc4b93-1aea-5224-b427-989af00f673e
-- title:
--   P2 M Positivity Theory Th KW Ser A phase two  67de5c9f17a4: P2 M Positivity Theory Th KW Ser A phase two  67de5c9f17a4
-- statement:
--   The P2 M Positivity Theory Th KW Ser A phase two  67de5c9f17a4 construction uses the P2 M Positivity Theory Th KW Ser A phase two  67de5c9f17a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutSerA.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutSerA.lean#L40-L48

import Definitions.hex_ae.hex_11.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutLat
import Definitions.hex_a4.hex_dc.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_HermitianFormRealCoordinateMatrixHermitianDetNeZ
import Definitions.hex_b5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPoincareSeriesThetaVacuum
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_eb.hex_d0.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutSerA
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory PositivityTheory.ThKW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)} {ι : (InfinitePlace F → ℂ) →+ AEF F E}
  {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)} {hc : HeisClosedF σ JS JT ξ₀ B.ψ} {w : 𝓞 E} {lam : ℕ →* ℂ}
  {Om : GAF σ JS × GAF σ JT →* Module.End ℂ (thetaSubF σ JS JT ξ₀ B.ψ)}
  {s : Matrix (IxF F nS nT) (IxF F nS nT) ℂ}
open scoped ContDiff
open PositivityTheory.ThKW.SerA

theorem P2M_PositivityTheory_ThKW_SerA_phase_two__67de5c9f17a4 {ψ : AddChar (AF F) ℂ} (hA : SelfDual (gamFF σ JS JT ξ₀ ψ) (latF F E nS nT Λ)) (w : 𝓞 E)
    {u : XFF F E nS nT} (hu : u ∈ latF F E nS nT Λ) : phaseF σ JS JT ξ₀ ψ w (2 • u) = 1 := by sorry

alias «PositivityTheory».«ThKW».«SerA».«phase_two'» := P2M_PositivityTheory_ThKW_SerA_phase_two__67de5c9f17a4
