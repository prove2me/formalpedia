-- Prove2me | Theorems.hex_63.hex_38.Thm_GlobalTheory_TrivFlag_arIn_powerSum_mul_vertical
-- name    : GlobalTheory.TrivFlag.arIn_powerSum_mul_vertical
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T06:49:06.767299+00:00
-- url     : https://prove2.me/theorems/6338192c-d661-5c31-8d1d-b56b2d6e46fa
-- title:
--   Triv Flag: ar In power Sum mul vertical
-- statement:
--   The Triv Flag construction uses the ar In power Sum mul vertical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticMixedVolumeKillsDifference.lean#L16-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticMixedVolumeKillsDifference.lean#L16-L64

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonomialEqProd
import Definitions.hex_65.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopTrue
import Definitions.hex_fb.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagAtOfLocalFlagStatement
import Definitions.hex_92.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFlagRootSymbolsPrimeStatement
import Definitions.hex_98.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeKillsDifference
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_Published_ArCalc_arMix
import Theorems.hex_4e.hex_5e.Thm_GlobalTheory_Published_CycleHeights_arMix
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open scoped Classical
open MvPolynomial
open Formalism.BasicNotions.DV

theorem GlobalTheory.TrivFlag.arIn_powerSum_mul_vertical (h2 : Hypotheses2) (hH : HypothesesH) {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j}
    {κ : Lv A} (s : FinalTheorems S κ) (x : ToroidalCompactificationData s) (Φ : s.Flag) (hd : ∀ c, (Φ.C c).Y.dim = Formalism.DegreeFormula.dimFl D.what₂.Tau N)
    (Sx : Finset ℕ) (R : ℝ) (hR : 2 ≤ R) (p : ℕ) (hp : p.Prime) (τ : D.what₂.Tau) (k : ℕ) (hk : 1 ≤ k)
    (y : Rt D.what₂.Tau N) (g : MvPolynomial (Vm D.what₂.Tau N) ℝ) :
    (arIn s Φ (metsOf x Φ)).arMix Sx R p
      (tagHT D.what₂.Tau _ (pk D _ τ k) * ((X (Sum.inl (false, y)) - X (Sum.inl (true, y))) * g)) = 0 := by sorry
