-- Prove2me | Theorems.hex_98.hex_79.Thm_GlobalTheory_HtGen_nefOver_step
-- name    : GlobalTheory.HtGen.nefOver_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T07:06:02.676817+00:00
-- url     : https://prove2.me/theorems/98799cb6-d853-51f2-bb5e-8ae1d4fd6150
-- title:
--   Ht Gen: nef Over step
-- statement:
--   The Ht Gen construction uses the nef Over step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicNormNefPartialSums.lean#L93-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicNormNefPartialSums.lean#L93-L112

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DualRef
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_99.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsComb
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_b8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsUnitRescaling
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsPullbackAlongCover
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_4a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHeightTensorAdditiveOnCurves
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicNormNefIndicatorsStatement
import Definitions.hex_22.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericOverPowerStatement
import Definitions.hex_c2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementExistsStatement
import Definitions.hex_e4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOverOfGeneratedStatement
import Definitions.hex_3d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSplitNormalBaseStatement
import Definitions.hex_1c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCharTangentFamilyStatement
import Definitions.hex_94.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicNormNefPartialSums
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_6a.hex_e5.Thm_Formalism_MainNotions_PlaneGram_TwistData_ChOK_dg
import Theorems.hex_dc.hex_e6.Thm_GlobalTheory_AnValPh1_hX
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtGen
open GlobalTheory.LineNorm GlobalTheory.Cartier
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {lv : Level H} {Xo : Moduli Dw lv} {c : Coeff lv} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β} {F : Type} [Field F] [NumberField F] {ε : F ≃+* c.F} (C : GlobalTheory.ShFam.FlagCpt Z ε)

theorem GlobalTheory.HtGen.nefOver_step [IsLocallyNoetherian Z.X] (hX : Z.X.IsSeparated) (V : Cover C.Y) (ρ' : V.X ⟶ Z.X)
    (hρ : V.j ≫ ρ' = V.π ≫ C.π ≫ GlobalTheory.Toroidal.genι Z) {l : ℕ} [hl : Fact l.Prime] (hc : CharFam Z.t ρ' l 2)
    {b : ℕ → Bool} (hb : b l = true) (σ : E →+* ℂ) {k : ℕ} (hk : k ≤ Dw.mult σ) {L : HermLB V.p}
    {a : ∀ s : F →+* ℂ, Pts C.Y s → ℝ}
    (h : Norms V L (fun y => ((∏ i : Fin k, dg C y σ (Fin.castLE hk i) : C.Y.Fnˣ) : C.Y.Fn)) a
      fun v e y => -∑ i : Fin k, symLog C b (.inl (σ, (Fin.castLE hk i : ℕ))) v e y) : NefOver L l := by sorry
