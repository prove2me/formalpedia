-- Prove2me | Theorems.hex_6a.hex_f5.Thm_GlobalTheory_SecJet_exists_mem_filt_jetFun_ne_zero
-- name    : GlobalTheory.SecJet.exists_mem_filt_jetFun_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:41:52.029897+00:00
-- url     : https://prove2.me/theorems/6af50a29-9385-5192-99c9-2e747b8a19d6
-- title:
--   Sec Jet: exists mem filt jet Fun ne zero
-- statement:
--   The Sec Jet construction uses the exists mem filt jet Fun ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetFiltrationSectionCombination.lean#L513-L535
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetFiltrationSectionCombination.lean#L513-L535

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_94.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentLinearCombinationIsTangent
import Definitions.hex_32.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFiltrationSectionCombination
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
noncomputable section
open GlobalTheory GlobalTheory.SecJet
open Orders

theorem GlobalTheory.SecJet.exists_mem_filt_jetFun_ne_zero :
    ∀ (K'' : Type) [Field K''] [NumberField K''] (P : Out.PolAV (Sp K'')) (m : ℕ) (v' : Fin m → (epsR K'' ⟶ P.A)) (x : Fin m → K'') (n r : ℕ) (b : Fin r → (lbPow P.L (4 * n)).Sec) (i₀ : (lbPow P.L (4 * n)).ι) (c₀ : K''), IsLieBasis v' → x ≠ 0 → 1 ≤ n → Function.Bijective (fun c : Fin r → K'' => secComb P.A.hom c b) → ⊤ ≤ (eSec P.A) ⁻¹ᵁ (lbPow P.L (4 * n)).U i₀ → c₀ ≠ 0 → ∀ i ≤ n, ∃ c ∈ filt (jetFun (tanComb x v') i₀ c₀ b) i, jetFun (tanComb x v') i₀ c₀ b i c ≠ 0 := by sorry
